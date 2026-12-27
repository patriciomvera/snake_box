import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s39521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 121506840682645) (lf 8486484144393913319452) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 792710507210866700) (lf 14161600707) (lf 14161600707)) (lf 1153045214564942032)) (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 1117009267901005908) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 855766399552307222) (lf 42336231399437) (lf 42336231399437)) (lf 130857723248842)) (node (node (lf 1543675923) (lf 1035927978913873974) (lf 1543675923) (lf 1543675923)) (node (lf 11068316686594672459788) (lf 8486484176279750525014) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14698586323) (lf 999907975236354118) (lf 14698586323) (lf 14698586323)) (lf 16712130775)) (node (node (lf 18143619768329) (lf 8412553050711841521688) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 666607517547266056) (lf 105015642841255) (lf 105015642841255)) (lf 1558297154224275530) (lf 3391773))) (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 4228112407) (lf 1116991675178090540) (lf 4228112407) (lf 4228112407)) (node (lf 15369674949) (lf 7010438369321756573716) (lf 15369674949) (lf 15369674949)) (lf 1859779)) (node (node (lf 112711552966797) (lf 1026904286984699928) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565637) (lf 7822257256844736544822) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 84669375381530) (lf 121509793800333) (lf 121509793800333)) (lf 909359)) (node (node (lf 83418980732527781374738436) (lf 1035947767908483083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 9150621011627589025888) (lf 4228243499) (lf 4228243499)) (lf 12544308434414017740820) (lf 2105589)) (node (node (lf 84122774184073) (lf 8265123213309972791320) (lf 84122774184073) (lf 84122774184073)) (node (lf 20938948632) (lf 720650713075810312) (lf 20938948632) (lf 20938948632)) (lf 15101305051) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 8486529189186280128556) (lf 53328528793625) (lf 53328528793625)) (node (lf 14430101703) (lf 792714904183635988) (lf 14430101703) (lf 14430101703)) (lf 61029942616135)) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 8486529194683838267446) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 7305766428382346068006) (lf 6375989319) (lf 6375989319)) (lf 679987)) (node (node (lf 117110136283269) (lf 8486204919017992585240) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288702993) (lf 747680009367633942) (lf 3288702993) (lf 3288702993)) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 120407060603027) (lf 819754098697355292) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 5903624713299868942348) (lf 4094124061) (lf 4094124061)) (lf 6510338079) (lf 3277113))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 123705863905425) (lf 1008908583192756282) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 720658409657204758) (lf 1663051) (lf 1663051)) (lf 1071983720075411622)) (node (node (lf 5435957257) (lf 119858847760395) (lf 5435957257) (lf 5435957257)) (node (lf 11611234467) (lf 8486529206778466173004) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292496) (lf 93465468403754) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2040053)) (node (node (lf 118207768879251) (lf 963869286505037848) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 134703731245130) (lf 12282388627) (lf 12282388627)) (lf 9076798001593970114710) (lf 3260687)) (node (node (lf 33537051025429) (lf 8412553052910864777244) (lf 33537051025429) (lf 33537051025429)) (node (lf 17248542881) (lf 7010438364923710062604) (lf 17248542881) (lf 17248542881)) (lf 1843297) (lf 3227975)))) (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 990879889489084564) (lf 8486529180390187106332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 7674737324360576057356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1153045214564843680)) (node (node (lf 1155085) (lf 12080701451) (lf 1155085) (lf 1155085)) (node (lf 12148056227) (lf 1035945574119817302) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920104460) (lf 8191246163922941165590) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 130857051963562)) (node (node (lf 10403094675) (lf 1035940071326973963) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 9150593984532266614870) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1071965570348154950) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 48929945346057) (lf 8412634115505134338072) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 6124994647185017716744) (lf 135802505322663) (lf 135802505322663)) (lf 12765570287405265141786) (lf 3522845))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 8486340038001930223660) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 675621314945531924) (lf 125907840311429) (lf 125907840311429)) (lf 57731139018789)) (node (node (lf 918828892453732493) (lf 98966516588572) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10846928735012479320070) (lf 8412670160794827784246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 882793493800976416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449944145)) (node (node (lf 99516339626131) (lf 1117015861950873696) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 1103503963624030216) (lf 7449600047) (lf 7449600047)) (lf 121510330671253) (lf 2007261)) (node (node (lf 720660063086346376) (lf 8412724187497681911832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834534455804051482) (lf 7305658325498614562824) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101305045) (lf 3506477))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 10625473221738958618640) (lf 918834391621926966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 8191246162823429537812) (lf 127008023109831) (lf 127008023109831)) (lf 108203214782563847118798918)) (node (node (lf 1695879) (lf 100067638165515) (lf 1695879) (lf 1695879)) (node (lf 96768164659336) (lf 9150503897146556252218) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448519) (lf 8191246172719034187814) (lf 14027448519) (lf 14027448519)) (lf 2007251)) (node (node (lf 7822230218758660702340) (lf 6862963498122637312024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450159) (lf 1103503965503078436) (lf 1450159) (lf 1450159)) (lf 122609976631495) (lf 3482023)) (node (node (lf 120409073901723) (lf 963869286773473308) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 6493920523659648335884) (lf 4228341815) (lf 4228341815)) (lf 123710025195727) (lf 3473723))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 954875283268862028) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 7305658333195195957270) (lf 120410416455883) (lf 120410416455883)) (lf 7047274597)) (node (node (lf 9731940489) (lf 125356405981191) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 8412679184486756958292) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101206733) (lf 936845485422542896) (lf 15101206733) (lf 15101206733)) (lf 2023543)) (node (node (lf 100615985488019) (lf 1035926880543096856) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 134705073422430) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769431) (lf 3227925)) (node (node (lf 33537319477261) (lf 8412634117704157593628) (lf 33537319477261) (lf 33537319477261)) (node (lf 17181425824) (lf 693631314334793740) (lf 17181425824) (lf 17181425824)) (lf 53332287299617) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 837768498280611884) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 999876089399148556) (lf 13758931139) (lf 13758931139)) (lf 6778806307)) (node (node (lf 81000834017446539126980612) (lf 98966247243783) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436579) (lf 1035947773143072858) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082829) (lf 1071939182068957206) (lf 114912724082829) (lf 114912724082829)) (lf 15906676941)) (node (node (lf 12013723795) (lf 1035944469373550603) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 8412724223781565628506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 1071971067906162768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147481)) (node (node (lf 1677893641) (lf 8412670144302153367576) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 7453160220494521352200) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122610245066907) (lf 3277089))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 8265096202707324796972) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 7674566191972782178324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13134604255219358924836)) (node (node (lf 647185) (lf 1035913683047514123) (lf 647185) (lf 647185)) (node (lf 88859811120685952352403462) (lf 8412679167994082541622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 87967910264864) (lf 1695823) (lf 1695823)) (lf 202317522337872)) (node (node (lf 99516339658901) (lf 1117019160485757030) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 675616917771436044) (lf 16040468655) (lf 16040468655)) (lf 9003002017000365523092) (lf 210014640652382)) (node (node (lf 87971199090824) (lf 9150611964845915668504) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911276699) (lf 891787499989942280) (lf 105015911276699) (lf 105015911276699)) (lf 14832803997) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 10805829789) (lf 1008906384169500726) (lf 10805829789) (lf 10805829789)) (node (lf 14027382921) (lf 8191291198819703324692) (lf 14027382921) (lf 14027382921)) (lf 131407143526567)) (node (node (lf 927837191354318982) (lf 112162266251275) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11812520072) (lf 8486529196882861523002) (lf 11812520072) (lf 11812520072)) (node (lf 14966972619) (lf 999890383721447462) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 47832447000599) (lf 8264916047727113371672) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 1103496269726875696) (lf 1466419) (lf 1466419)) (lf 122609976533143) (lf 3227913)) (node (node (lf 981886983952629915) (lf 1035926880811532316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 7453151215494289850380) (lf 12819325111) (lf 12819325111)) (lf 122610245099727) (lf 3162431))) (node (node (node (lf 1188963496369373188) (lf 3441021) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532131) (lf 1026932877306921036) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 765694405930991638) (lf 14698520779) (lf 14698520779)) (lf 1621361843598311524)) (node (node (lf 10805715081) (lf 126455917625355) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 1071953475720118320) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147447)) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 5534653800828964536328) (lf 1499191) (lf 1499191)) (lf 53332287332377) (lf 3277079)) (node (node (lf 10478020865789331144716) (lf 8412670146501176623132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4765294659) (lf 8191093036038052151308) (lf 4765294659) (lf 4765294659)) (lf 12986944728738332016672) (lf 3440973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 981883686356729900) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 5682272796012252938260) (lf 125908377182403) (lf 125908377182403)) (lf 15369789603)) (node (node (lf 112711552868493) (lf 918817895927611416) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056197) (lf 1117015864970772576) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871693) (lf 765696604954247194) (lf 130305886871693) (lf 130305886871693)) (lf 909415)) (node (node (lf 7748434236364146507923) (lf 1026938369496236043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 9150612001129799385178) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1071978764487688286) (lf 48933972254741) (lf 48933972254741)) (lf 140754200477940)) (node (node (lf 5972959257) (lf 8265105198911463276568) (lf 5972959257) (lf 5972959257)) (node (lf 8120623129) (lf 675614717875765256) (lf 8120623129) (lf 8120623129)) (lf 999920078253867162) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 8265105209906579554348) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 8191093040436098662420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1099004218327990436)) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 15503581351) (lf 8486484158687564480566) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 936838889426518052) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 117110136316053) (lf 7822122132363240767512) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 134699570495500) (lf 12819226791) (lf 12819226791)) (lf 52232775720983) (lf 17249018081)) (node (node (lf 87421711769747) (lf 8264916049926136627228) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454618) (lf 999873891047030792) (lf 104466155454618) (lf 104466155454618)) (lf 53332690034775) (lf 3424567))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 10805813393) (lf 918836590645182522) (lf 10805813393) (lf 10805813393)) (node (lf 114362498449544) (lf 1071938082557329428) (lf 114362498449544) (lf 114362498449544)) (lf 131407143297191)) (node (node (lf 3288473613) (lf 117659824472071) (lf 3288473613) (lf 3288473613)) (node (lf 10994520702000933650442) (lf 9150539935839179931724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 8191246174918057443370) (lf 16040845519) (lf 16040845519)) (lf 1108019663920054450)) (node (node (lf 84023517546404981246148614) (lf 819754098428919832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 1103503967784779846) (lf 12148170915) (lf 12148170915)) (lf 999917328870719638) (lf 3195149)) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292319) (lf 666609717644263436) (lf 12819292319) (lf 12819292319)) (lf 1008928926708973726) (lf 3350935))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 11476983971) (lf 981901279079645268) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 792716004769005590) (lf 14698504387) (lf 14698504387)) (lf 16040878283)) (node (node (lf 14027071633) (lf 918834388602028086) (lf 14027071633) (lf 14027071633)) (node (lf 33538124849165) (lf 8486529211176512684116) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 104460584681534) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 7896026205551422750854) (lf 9150404799263056248856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691307031) (lf 5682263782215928414216) (lf 3691307031) (lf 3691307031)) (lf 12691900407449987498008) (lf 3195163)) (node (node (lf 121506840682651) (lf 8412679153700431380508) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 747674510937079820) (lf 13624713411) (lf 13624713411)) (lf 141302345490641) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 121506840682637) (lf 8412724189696705167388) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 855760900920426508) (lf 15235342531) (lf 15235342531)) (lf 1013431976714698912)) (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 981902378591273046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 8191237156723686408214) (lf 44535388872717) (lf 44535388872717)) (lf 130857723248810)) (node (node (lf 1812111379) (lf 1035927976698888203) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 9150566962934502342742) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 108858631192646) (lf 14295916739) (lf 14295916739)) (lf 16712130743)) (node (node (lf 2214797335) (lf 9150422813661565763608) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 666607518621007880) (lf 105015642841239) (lf 105015642841239)) (lf 1558297154224275482) (lf 3440925))) (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 7822257251347178405932) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 7674521155976508391444) (lf 14295801989) (lf 14295801989)) (lf 1859747)) (node (node (lf 774704907479523460) (lf 1035911486239457304) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8412526040113556504708) (lf 7896161326730020814902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 999883786651680794) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055)) (node (node (lf 86321931657363) (lf 1026943869403299936) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (lf 12544308436063486509076) (lf 2105581)) (node (node (lf 88520954929289) (lf 8412697165899917639704) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 8191075019440519381000) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 9150611975841031946284) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 8191147083631627206676) (lf 15503843527) (lf 15503843527)) (lf 61029942616103)) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 9150611981338590085174) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 855775194571587622) (lf 7449731143) (lf 7449731143)) (lf 13651122103079349665842)) (node (node (lf 6641530511650192507012) (lf 9150287705672744402968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369121227842879504) (lf 134700241584150) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 103367511432038939215151126) (lf 3252619)) (node (node (lf 120409073885339) (lf 837768497206870044) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 6051198665889813790732) (lf 4094009373) (lf 4094009373)) (lf 6376087639) (lf 3309881))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 15100813465) (lf 1026922981702271034) (lf 15100813465) (lf 15100813465)) (node (lf 12175202411205714526218) (lf 8191075027137100775446) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1108012517094375590)) (node (node (lf 3288604689) (lf 123157382692871) (lf 3288604689) (lf 3288604689)) (node (lf 12550774955) (lf 9150611993433217990732) (lf 12550774955) (lf 12550774955)) (node (lf 14027448525) (lf 1071950177185366058) (lf 14027448525) (lf 14027448525)) (lf 2007269)) (node (node (lf 100615985504407) (lf 981883685014552600) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 1103503968455868496) (lf 12550824099) (lf 12550824099)) (lf 53332287348821) (lf 3293455)) (node (node (lf 33537051025421) (lf 8486340029205837201436) (lf 33537051025421) (lf 33537051025421)) (node (lf 17248428193) (lf 675616915825278988) (lf 17248428193) (lf 17248428193)) (lf 53332690018385) (lf 3260743)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 990879889489084556) (lf 9150611967044938924060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 891789699013197836) (lf 1613893) (lf 1613893)) (lf 1153045214430625952)) (node (node (lf 24740957888517) (lf 126452897726475) (lf 24740957888517) (lf 24740957888517)) (node (lf 15369281699) (lf 1117010367412633686) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 909809594007109654) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1941733)) (node (node (lf 12013707411) (lf 1117004866834595916) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 8486529212276024311894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 999910174259609674) (lf 14430134419) (lf 14430134419)) (lf 1117028512710705334)) (node (node (lf 5972893719) (lf 9150503878454858579992) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322647) (lf 6272568599774962565128) (lf 135802505322647) (lf 135802505322647)) (lf 122610379350171) (lf 3178785))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 9150422824656682041388) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 8781325800401094754324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13134604255219359170628)) (node (node (lf 918828892453707908) (lf 98966515712011) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144907794593103878) (lf 8486457137089800208438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 8191237162221244547104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449944113)) (node (node (lf 117108525670547) (lf 1035953267681312868) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 134699302060040) (lf 11879702699) (lf 11879702699)) (lf 1098999269653364932) (lf 1941725)) (node (node (lf 87971199107220) (lf 8486511163792654336024) (lf 87971199107220) (lf 87971199107220)) (node (lf 11584825526706189451290) (lf 855758702970912776) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101305037) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 87046200935750735069642768) (lf 954863188640956470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 891794097059708948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 108203214782563847118798886)) (node (node (lf 1433759) (lf 102266661453831) (lf 1433759) (lf 1433759)) (node (lf 11812520100) (lf 7896161328929044070458) (lf 11812520100) (lf 11812520100)) (node (lf 14966989007) (lf 891803992664358950) (lf 14966989007) (lf 14966989007)) (lf 2007219)) (node (node (lf 7822230220957683957892) (lf 7822194189957278826520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450157) (lf 134701315325990) (lf 1450157) (lf 1450157)) (lf 122609976631447) (lf 3514795)) (node (node (lf 120409073868947) (lf 981883685282988060) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 7010429357724455305228) (lf 4228341791) (lf 4228341791)) (lf 123710025195679) (lf 3506491))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 963882482523619404) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 747680007421476886) (lf 13893214411) (lf 13893214411)) (lf 66527500755045)) (node (node (lf 10805715085) (lf 125356406268004) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8486466160781729382484) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 936845486496284720) (lf 14027432081) (lf 14027432081)) (lf 991351)) (node (node (lf 118208171532435) (lf 1116991673835913240) (lf 118208171532435) (lf 118208171532435)) (node (lf 134152566751396) (lf 1071978764957499486) (lf 134152566751396) (lf 134152566751396)) (lf 53332287348761) (lf 3162391)) (node (node (lf 10477894764999764770828) (lf 8486421093999130017820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140750240481440) (lf 693631315408535564) (lf 140750240481440) (lf 140750240481440)) (lf 1585320401457315920) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 2214846491) (lf 918833291573428268) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 76972793987084) (lf 14295802051) (lf 14295802051)) (lf 15504023779)) (node (node (lf 95117487743109) (lf 98966248153112) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 1117012566435889242) (lf 12148121765) (lf 12148121765)) (node (lf 121509793849541) (lf 1071939182069088278) (lf 121509793849541) (lf 121509793849541)) (lf 15906676909)) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693858444) (lf 8486511200076538052698) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 122052770775128) (lf 1744981) (lf 1744981)) (lf 8121032793)) (node (node (lf 5972893717) (lf 8486457120597125791768) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974220161174) (lf 7674521149379438624776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122610245001371) (lf 3162407))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 8412670155297269645356) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 720657310145576980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130307497435301)) (node (node (lf 385035) (lf 98967589584903) (lf 385035) (lf 385035)) (node (lf 12282290339) (lf 8486466144289054965814) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 999887085186564128) (lf 5436465227) (lf 5436465227)) (lf 202317522337840)) (node (node (lf 117108525703317) (lf 1117019159478976523) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1103478675124649996) (lf 11745452199) (lf 11745452199)) (lf 1098999269653250196) (lf 210014640652350)) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 909801897425715208) (lf 105015911211163) (lf 105015911211163)) (lf 14832738461) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 10805829785) (lf 1026920782679015478) (lf 10805829785) (lf 10805829785)) (node (lf 14027366537) (lf 936830093333495828) (lf 14027366537) (lf 14027366537)) (lf 127008828350631)) (node (node (lf 1187857) (lf 116560312827911) (lf 1187857) (lf 1187857)) (node (lf 11812503688) (lf 9150611983537613340730) (lf 11812503688) (lf 11812503688)) (node (lf 16040714443) (lf 1071947978162110502) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 47832447049751) (lf 8412490000317058220056) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 134701986414640) (lf 3959873587) (lf 3959873587)) (lf 135804653068439) (lf 3260681)) (node (node (lf 981886983818403986) (lf 1116991674104348700) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 7674512144379207122956) (lf 12819325103) (lf 12819325103)) (lf 122610245099679) (lf 3211583))) (node (node (node (lf 1188963496839159814) (lf 3473789) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11476967587) (lf 1035940076561678412) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 765694407004733462) (lf 120410416439491) (lf 120410416439491)) (lf 16040960171)) (node (node (lf 11879456905) (lf 136351522422791) (lf 11879456905) (lf 11879456905)) (node (lf 33538393350181) (lf 8412724220483030745172) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1071953475720249392) (lf 1728595) (lf 1728595)) (lf 974951)) (node (node (lf 7895918115861830975622) (lf 8264961083723387158552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309043) (lf 630578720528236552) (lf 4228309043) (lf 4228309043)) (lf 66526426865689) (lf 3293463)) (node (node (lf 10478020867438799912972) (lf 8486457122796149047324) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5033730115) (lf 738667311682322444) (lf 5033730115) (lf 5033730115)) (lf 1585320401054597152) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 1008905284121002028) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 5903633724897170210836) (lf 14295867589) (lf 14295867589)) (lf 1892579)) (node (node (lf 95118293049477) (lf 963853892201398296) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369412773) (lf 1035953270701211748) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301381) (lf 792718202718519322) (lf 121510062301381) (lf 121510062301381)) (lf 7449927759)) (node (node (lf 1220629) (lf 1035945568885194763) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 9150621008329054142554) (lf 4228259887) (lf 4228259887)) (lf 12544308436063486623812) (lf 16712122612)) (node (node (lf 5972893705) (lf 8412679151501408124952) (lf 5972893705) (lf 5972893705)) (node (lf 20938407960) (lf 7305604282303086018568) (lf 20938407960) (lf 20938407960)) (lf 999920078253801626) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 9150548925446248644652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165251) (lf 765693306419363860) (lf 13893165251) (lf 13893165251)) (lf 9003074083391570215076)) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503646887) (lf 8412724203990356328502) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 999889284209819684) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 99516339626117) (lf 7895909108658213191704) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452263) (lf 1103469879568367636) (lf 16040452263) (lf 16040452263)) (lf 48934106488855) (lf 2105593)) (node (node (lf 102815008792731) (lf 8412490002516081475612) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 1071931485487693832) (lf 104466155389082) (lf 104466155389082)) (lf 6510338139) (lf 3178809))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 123705863938193) (lf 954865387664212026) (lf 123705863938193) (lf 123705863938193)) (node (lf 13289160840) (lf 693636811892932630) (lf 13289160840) (lf 13289160840)) (lf 135805189808295)) (node (node (lf 5435957261) (lf 117659824873558) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 8412679180088710447180) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 891806191687614506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 991349)) (node (node (lf 84023517546408279848181766) (lf 837768496938434584) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 134703462809670) (lf 12148170899) (lf 12148170899)) (lf 1108007568553951382) (lf 3162383)) (node (node (lf 18143888236557) (lf 9150404801462079504412) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 8781316788803793485836) (lf 860289795624386718) (lf 860289795624386718)) (lf 1008928926708908190) (lf 3547567))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 12013854883) (lf 1008922876843917396) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 8781442895090918227990) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040878251)) (node (node (lf 14027202705) (lf 963870384875814966) (lf 14027202705) (lf 14027202705)) (node (lf 11068316686594672508964) (lf 9150611997831264501844) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5839151171) (lf 909834882774548548) (lf 5839151171) (lf 5839151171)) (lf 7986798647)) (node (node (lf 1253401) (lf 7527109335172172431384) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 5903624711100845686792) (lf 30239992635415) (lf 30239992635415)) (lf 12691900407449987481624) (lf 3244315)) (node (node (lf 86322065875085) (lf 9150548916650155622428) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 765688908372852748) (lf 14161584323) (lf 14161584323)) (lf 123710025113761) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 121506572181645) (lf 8486511165991677591580) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 882782498684698636) (lf 14161633475) (lf 14161633475)) (lf 1153045214564941984)) (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 1008923976355545174) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 8781532967083465801750) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 130857723052202)) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 8412724221582542372950) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 999907975907491910) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 48930482233367) (lf 7822338305145354944536) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617327796375) (lf 5682272789415183171592) (lf 100617327796375) (lf 100617327796375)) (lf 1558297154224209946) (lf 3473693))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 7896044227642150830124) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 675621313871790100) (lf 15369543813) (lf 15369543813)) (lf 1876069)) (node (node (lf 918820095555379332) (lf 1035911484024225803) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1368103) (lf 8043735279319965663286) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 765699903489130528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 99516071190675) (lf 1035951068658057312) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 1103478674856214536) (lf 4228243495) (lf 4228243495)) (lf 121510330785989) (lf 2105565)) (node (node (lf 88520954912905) (lf 8486484142194890063896) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 720650714149552136) (lf 34638576050203) (lf 34638576050203)) (lf 14832853197) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777233) (lf 9150620983040286703660) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503909063) (lf 792714905257377812) (lf 15503909063) (lf 15503909063)) (lf 57731273252903)) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 11879637129) (lf 9150620988537844842550) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 8191210143922015158310) (lf 7449862223) (lf 7449862223)) (lf 2023669)) (node (node (lf 7822122132367603810436) (lf 810742501127585816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 1103503964831989786) (lf 11879702701) (lf 11879702701)) (lf 103367511405016791359471638) (lf 3318163)) (node (node (lf 102815008776339) (lf 918833290499686428) (lf 102815008776339) (lf 102815008776339)) (node (lf 1423171021246398492) (lf 6124985642184786214924) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 105784551419033653416149022) (lf 3359035))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 15100813457) (lf 1035930180957028410) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 720658410730946582) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1108016365720617126)) (node (node (lf 5436088337) (lf 123157383012448) (lf 5436088337) (lf 5436088337)) (node (lf 12550791339) (lf 9150621000632472748108) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573325) (lf 882802290967740464) (lf 123709085573325) (lf 123709085573325)) (lf 2007253)) (node (node (lf 118208171548823) (lf 1008905282778824728) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 134704133898320) (lf 12550824083) (lf 12550824083)) (lf 66526426882133) (lf 3326223)) (node (node (lf 18143888187405) (lf 9150422815860589019164) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752126112) (lf 675616916899020812) (lf 12752126112) (lf 12752126112)) (lf 53332690018337) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 9150620974244193681436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 909804096448970764) (lf 55531042086981) (lf 55531042086981)) (lf 1859683)) (node (node (lf 42334217805837) (lf 702645113813434392) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499043) (lf 1008926175378800730) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 999881586957287446) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941709)) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 9150611998930776129622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 999913472794493008) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 18143619751945) (lf 7896161310237346398232) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 7010438362724686807048) (lf 135801968320663) (lf 135801968320663)) (lf 121510733373595) (lf 3211553))) (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 7896161321232462676012) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 693635712381304852) (lf 1630279) (lf 1630279)) (lf 13134604255219359170596)) (node (node (lf 253969) (lf 819740903148535836) (lf 253969) (lf 253969)) (node (lf 10847144912192639614982) (lf 9150539923744552026166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 936836690403262496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505)) (node (node (lf 117110136283283) (lf 1035953265466703883) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 666609718516678668) (lf 11879702695) (lf 11879702695)) (lf 1098999269653364884) (lf 140753864851676)) (node (node (lf 84122707067016) (lf 9150593950447406153752) (lf 84122707067016) (lf 84122707067016)) (node (lf 11584834533905444192282) (lf 891787498916200456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15101304989) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 10625756950164884619280) (lf 963870387895713846) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027382981) (lf 7674755343157132083220) (lf 14027382981) (lf 14027382981)) (lf 108203214755541699262988326)) (node (node (lf 1695903) (lf 102266662084666) (lf 1695903) (lf 1695903)) (node (lf 96768164659336) (lf 8412679170193105797178) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 999890383050309670) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 7822230220957885309060) (lf 7895981166252251250712) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686289) (lf 1103490772168654896) (lf 11879686289) (lf 11879686289)) (lf 118211661586583) (lf 3178761)) (node (node (lf 837756402579759250) (lf 1008905283047260188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228309023) (lf 7231790286609372577804) (lf 4228309023) (lf 4228309023)) (lf 123710025162959) (lf 3522875))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2885984291) (lf 981896881033134156) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 8191102048734865047574) (lf 120410282221763) (lf 120410282221763)) (lf 8121032807)) (node (node (lf 11879456909) (lf 125356405981195) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 9150548947436481200212) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 999895880608448560) (lf 123709085556881) (lf 123709085556881)) (lf 8121147495)) (node (node (lf 118209782145171) (lf 7527091320773662916632) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566751380) (lf 134706147213416) (lf 134152566751380) (lf 134152566751380)) (lf 66526426882073) (lf 3211543)) (node (node (lf 10478020867438799962132) (lf 7896161312436369653788) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17181311136) (lf 7305631306099873546252) (lf 17181311136) (lf 17181311136)) (lf 1585320401457315872) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 2214846487) (lf 954862088592457772) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 999876090070286348) (lf 15369543875) (lf 15369543875)) (lf 1876195)) (node (node (lf 95118293082253) (lf 98966247243787) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 1026943872423198816) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 8191075029336124031002) (lf 130305886871749) (lf 130305886871749)) (lf 15906480301)) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 9150593986731289870426) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1071978764487606360) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466164312)) (node (node (lf 2214797321) (lf 9150539907251877609496) (lf 2214797321) (lf 2214797321)) (node (lf 1107986125593821334) (lf 675614716802023432) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 120410684874907) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 8486457131592242069548) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504384708614) (lf 8191075026037589147668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1099008066820260036)) (node (node (lf 385055) (lf 98967589584907) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 9150548930943806783542) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 8191120070829955956772) (lf 5436465223) (lf 5436465223)) (lf 202317522141232)) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 1103496267310956556) (lf 12819226795) (lf 12819226795)) (lf 1761367) (lf 210014640521278)) (node (node (lf 50031738724379) (lf 810742501396021276) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 999873890375893000) (lf 102816351084699) (lf 102816351084699)) (lf 8265136760400524181660) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15100813471) (lf 1035927981933772854) (lf 15100813471) (lf 15100813471)) (node (lf 13960265924) (lf 999880487445659668) (lf 13960265924) (lf 13960265924)) (lf 135805726941383)) (node (node (lf 1140957193) (lf 116560313245780) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 9150620990736868098106) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8191147095726255112234) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 8486276976612030644248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 134702925938750) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3293449)) (node (node (lf 981886983952621714) (lf 7822239228152575868956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 666609716570521612) (lf 12819325087) (lf 12819325087)) (lf 1008928926708973774) (lf 3244351))) (node (node (node (lf 10268778629) (lf 3506557) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 1117004869854494796) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 7231916392896497319958) (lf 13893198019) (lf 13893198019)) (lf 15906660555)) (node (node (lf 14026940553) (lf 136351522545784) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 8486511196778003169364) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 936853183077679166) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 7896026202252887867526) (lf 8412535036313332006936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309031) (lf 630578721601978376) (lf 4228309031) (lf 4228309031)) (lf 66526963769369) (lf 3326231)) (node (node (lf 88521223397525) (lf 9150539909450900865052) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 7305658327697637818380) (lf 5033746499) (lf 5033746499)) (lf 123710025212113) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 4228112411) (lf 1026919682630516780) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 6051207677487115059220) (lf 15369609413) (lf 15369609413)) (lf 15504007363)) (node (node (lf 112710479093893) (lf 1008889888475185176) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369281669) (lf 1117018063994028132) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 882790195266093082) (lf 130306155323589) (lf 130306155323589)) (lf 7449927727)) (node (node (lf 46731190542357) (lf 1117010364392734806) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8486529217773582450784) (lf 7449485359) (lf 7449485359)) (lf 12544308436063486623764) (lf 17181909236)) (node (node (lf 84628054144109948558278664) (lf 8486466127796380549144) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 20938948662) (lf 693629115311538184) (lf 20938948662) (lf 20938948662)) (lf 990912328639266970) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 8412724198492798189612) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 8191120062033862934548) (lf 14430036163) (lf 14430036163)) (lf 1099008066820014244)) (node (node (lf 1187975) (lf 981879282806915083) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 8486511180285328752694) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 765703203097755686) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 117108525670533) (lf 8264843990133075312664) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 134700107235348) (lf 16040583343) (lf 16040583343)) (lf 47834326425623) (lf 2105569)) (node (node (lf 120407194837147) (lf 8486276978811053899804) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816283967642) (lf 5534689831825006821388) (lf 102816283967642) (lf 102816283967642)) (lf 6510338135) (lf 3211577))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 15100813469) (lf 963872586918969402) (lf 15100813469) (lf 15100813469)) (node (lf 13960265864) (lf 693636812966674454) (lf 13960265864) (lf 13960265864)) (lf 1108016365720846534)) (node (node (lf 2214731785) (lf 117659824472075) (lf 2214731785) (lf 2214731785)) (node (lf 11745468587) (lf 9150548943038434689100) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 936842187961401386) (lf 1712209) (lf 1712209)) (lf 958565)) (node (node (lf 84023517546408279781031942) (lf 918833290231250968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 1103496271471706186) (lf 12550856883) (lf 12550856883)) (lf 1108003719927611542) (lf 3211535)) (node (node (lf 33537319477275) (lf 7822257242551085383708) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819243169) (lf 5903633720499123699724) (lf 12819243169) (lf 12819243169)) (lf 1008928926440472734) (lf 3162439))) (node (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (node (lf 15235080355) (lf 1026937275353432148) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 855766398478565398) (lf 1679437) (lf 1679437)) (lf 16040681643)) (node (node (lf 7674638256168252833928) (lf 1008906381149601846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11068316686594672508940) (lf 9150621005030519259220) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839151123) (lf 8191291225207982391364) (lf 5839151123) (lf 5839151123)) (lf 7986667575)) (node (node (lf 18143619768341) (lf 7822257240352062128152) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 7305577260705321746440) (lf 34638307581975) (lf 34638307581975)) (lf 1794139) (lf 3293467)) (node (node (lf 121506572230805) (lf 8265123215508996046876) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8191120057635816423436) (lf 15235326147) (lf 15235326147)) (lf 123709890896033) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 720662262378037388) (lf 9150593952646429409308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 882782499758440460) (lf 15235375299) (lf 15235375299)) (lf 9445746397716005126304)) (node (node (lf 614411) (lf 83571943604235) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 1026938374865059926) (lf 11611185315) (lf 11611185315)) (node (lf 12248998395249496195084) (lf 891795195497594902) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 129757540335786)) (node (node (lf 10134659219) (lf 1035930175722176523) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 8486511197877514797142) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8781650087062056714310) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 1677910025) (lf 8265060162915189489688) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 5903633718300100444168) (lf 105015642742935) (lf 105015642742935)) (lf 1558295504352788506) (lf 3490077))) (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 8412553061706957799468) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 8191029990041315360788) (lf 117111747289221) (lf 117111747289221)) (lf 57731139264581)) (node (node (lf 918828891648401540) (lf 1116976279532273688) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540203047) (lf 8265096208204882935862) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 7674728328156437577760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407076245678)) (node (node (lf 117108257235091) (lf 1035951066443415563) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 1103496267042521096) (lf 7449468967) (lf 7449468967)) (lf 117112149942421) (lf 2007277)) (node (node (lf 720660063086346376) (lf 9150566928849641881624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834534455804051498) (lf 7010510420318724866056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832853149) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 53328528744465) (lf 837769598329110582) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023044291) (lf 855765300040679444) (lf 127008023044291) (lf 127008023044291)) (lf 61029808136231)) (node (node (lf 1433735) (lf 100067638829110) (lf 1433735) (lf 1433735)) (node (lf 11879620745) (lf 8486421110491804434490) (lf 11879620745) (lf 11879620745)) (node (lf 14027448523) (lf 855775195645329446) (lf 14027448523) (lf 14027448523)) (lf 2007267)) (node (node (lf 7822230220957885309074) (lf 6715389545532692463640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 1103503965234642976) (lf 11879702701) (lf 11879702701)) (lf 103367511432038939215052822) (lf 3350935)) (node (node (lf 120407194820755) (lf 954862087518715932) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (lf 123710025195735) (lf 3391803))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 8264866511433774596240) (lf 1116994974249844794) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 113813212455107) (lf 738672808166719510) (lf 113813212455107) (lf 113813212455107)) (lf 9076870067985174806694)) (node (node (lf 5436219409) (lf 123157382692875) (lf 5436219409) (lf 5436219409)) (node (lf 12550758563) (lf 8265105231896812109908) (lf 12550758563) (lf 12550758563)) (node (lf 15101206735) (lf 8781541988576371720240) (lf 15101206735) (lf 15101206735)) (lf 2007221)) (node (node (lf 118209782161559) (lf 1026919681288339480) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 1103512764549021776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 48934106603545) (lf 3195157)) (node (node (lf 33537319477269) (lf 8265060165114212745244) (lf 33537319477269) (lf 33537319477269)) (node (lf 17181425840) (lf 6272586616372495335436) (lf 17181425840) (lf 17181425840)) (lf 53332689952801) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 990879889489035404) (lf 819754099771097132) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 936825695286984716) (lf 55531042021381) (lf 55531042021381)) (lf 6913040483)) (node (node (lf 80999653353768227677749252) (lf 774702707851493400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 1026940573888315482) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 82470352125974) (lf 114912724082885) (lf 114912724082885)) (lf 1941677)) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 9150621006130030886998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 114356189331536) (lf 14698569875) (lf 14698569875)) (lf 8121147497)) (node (node (lf 2214797333) (lf 8265096191712208519192) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 7305586267904576503816) (lf 855784546461073558) (lf 855784546461073558)) (lf 122610245066955) (lf 3244321))) (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10671579287) (lf 8043735273822407524396) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 6493974571253223391252) (lf 56630687883331) (lf 56630687883331)) (lf 13134604253569890156580)) (node (node (lf 385041) (lf 1008892087498440732) (lf 385041) (lf 385041)) (node (lf 10847144912193109417990) (lf 8265105215404137693238) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898083468) (lf 999887084515426336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7047094321)) (node (node (lf 86321931657349) (lf 1117018060974129252) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819243183) (lf 1103463281961631756) (lf 12819243183) (lf 12819243183)) (lf 1098995421161226388) (lf 7449862207)) (node (node (lf 87971199107208) (lf 8486529178191163850776) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276715) (lf 8191246156226359771144) (lf 105015911276715) (lf 105015911276715)) (lf 14832804045) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 10625756950164750401552) (lf 981884786405228598) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277897) (lf 936830092259754004) (lf 13356277897) (lf 13356277897)) (lf 131407143526599)) (node (node (lf 1695919) (lf 102266661453835) (lf 1695919) (lf 1695919)) (node (lf 11141415048) (lf 9150548933142830039098) (lf 11141415048) (lf 11141415048)) (node (lf 13893198023) (lf 91266445148198) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 1237015) (lf 8043555118842196099096) (lf 1237015) (lf 1237015)) (node (lf 1450129) (lf 1103492971191943216) (lf 1450129) (lf 1450129)) (lf 135804653068487) (lf 3211529)) (node (node (lf 981871590655615122) (lf 1026919681556774940) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732412989545260630046) (lf 7305577262904345001996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123710025162911) (lf 3277117))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2886000675) (lf 1008918478797406284) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 747680008495218710) (lf 13758980291) (lf 13758980291)) (lf 8121032805)) (node (node (lf 14026940557) (lf 126455917895782) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 8486484175180238897236) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 96764003287088) (lf 15101206673) (lf 15101206673)) (lf 8121147479)) (node (node (lf 118209782210711) (lf 7822239225953552613400) (lf 118209782210711) (lf 118209782210711)) (node (lf 134152566636692) (lf 5460866824533992112136) (lf 134152566636692) (lf 134152566636692)) (lf 66526963769429) (lf 3227927)) (node (node (lf 10478020867438799962124) (lf 8265096193911231774748) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1597507) (lf 720652912099065868) (lf 1597507) (lf 1597507)) (lf 1585320401457250336) (lf 3391821)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 4228128799) (lf 963869287847215148) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1071933684510949388) (lf 117111747289283) (lf 117111747289283)) (lf 15369789635)) (node (node (lf 112710479126669) (lf 819738704125280280) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369347237) (lf 1035951071677956192) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 747682206444732442) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 14161240211) (lf 1026938369496236039) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 8486529214475047567450) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 130849266532440) (lf 46734814781461) (lf 46734814781461)) (lf 140754200477940)) (node (node (lf 48930482233353) (lf 8043744270026546003992) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220062870) (lf 8191029983444245594120) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 999920078253867210) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504854511622) (lf 720657311219318804) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1099008066820260004)) (node (node (lf 647199) (lf 819749699241558060) (lf 647199) (lf 647199)) (node (lf 12282355879) (lf 8412697182392592056374) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 8191147092427720228900) (lf 6376005711) (lf 6376005711)) (lf 202317119488048)) (node (node (lf 117108257235077) (lf 810733705034432536) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452267) (lf 1103503963892465676) (lf 16040452267) (lf 16040452267)) (lf 52232775721031) (lf 210014103650366)) (node (node (lf 85232590957989897410068490) (lf 7822194192156302082076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 74773770731528) (lf 104466155454634) (lf 104466155454634)) (lf 1826911) (lf 3408183))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 1116992775226589238) (lf 10805813401) (lf 10805813401)) (node (lf 114362498449544) (lf 81370840498196) (lf 114362498449544) (lf 114362498449544)) (lf 135805726941351)) (node (node (lf 2214731789) (lf 116560312827915) (lf 2214731789) (lf 2214731789)) (node (lf 10994466657705893576714) (lf 8265096220299510841420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 882798991359115306) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 84023517438318590189256710) (lf 9150359763266782461976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 1103496271203270726) (lf 12550840499) (lf 12550840499)) (lf 1108007568553951430) (lf 3326217)) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 8191020978444014092300) (lf 12819292335) (lf 12819292335)) (lf 8265145767599913156766) (lf 3309887))) (node (node (node (lf 10268778629) (lf 3539325) (lf 10268778629) (lf 10268778629)) (node (lf 15235063971) (lf 963886880570130516) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 792716003695263766) (lf 14698537163) (lf 14698537163)) (lf 15906463915)) (node (node (lf 11879587985) (lf 136351522422795) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350157) (lf 9150593983432754987092) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 999903577189843006) (lf 6107603027) (lf 6107603027)) (lf 974903)) (node (node (lf 7896026205551489900678) (lf 8486322012608304431128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309015) (lf 5534689829625983565832) (lf 4228309015) (lf 4228309015)) (lf 12691792317210438565912) (lf 3522841)) (node (node (lf 88521223397517) (lf 8265105201110486532124) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 747674509863337996) (lf 13356277955) (lf 13356277955)) (lf 123710025212065) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 6375596059) (lf 1035926881885274156) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 6493929535256949604372) (lf 13758931077) (lf 13758931077)) (lf 15504007331)) (node (node (lf 112711552835717) (lf 1026904284635267079) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229502117) (lf 1117019163505655910) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 999883785980543002) (lf 130306155323533) (lf 130306155323533)) (lf 909391)) (node (node (lf 10182728842672787832836) (lf 1008926172358901850) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3154468903) (lf 9150612004428334268512) (lf 3154468903) (lf 3154468903)) (lf 102762974708232082422267924) (lf 25502318652)) (node (node (lf 88520954929301) (lf 9150548914451132366872) (lf 88520954929301) (lf 88520954929301)) (node (lf 171531867439128) (lf 8191047997842755108872) (lf 171531867439128) (lf 171531867439128)) (lf 999919527894007962) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 18144022470681) (lf 9150593961442522431532) (lf 18144022470681) (lf 18144022470681)) (node (lf 15503777987) (lf 765693307493105684) (lf 15503777987) (lf 15503777987)) (lf 1892455)) (node (node (lf 1302673) (lf 1008900883591462956) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 8781442903887011250214) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 117110136348821) (lf 8412417942723020161048) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 134700107366420) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 3187075)) (node (node (lf 102814874558611) (lf 9150359765465805717532) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 5682263784414951669772) (lf 4094124077) (lf 4094124077)) (lf 6510338127) (lf 3227961))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 10805780625) (lf 981886985428484154) (lf 10805780625) (lf 10805780625)) (node (lf 13960249480) (lf 7674566193072293806102) (lf 13960249480) (lf 13960249480)) (lf 1108016365720846502)) (node (node (lf 3288473609) (lf 119858848129114) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 9150593979034708475980) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 999892582073565226) (lf 6510223437) (lf 6510223437)) (lf 958549)) (node (node (lf 100615582834835) (lf 954862087250280472) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1103503968053215306) (lf 12282388643) (lf 12282388643)) (lf 1108007568553853078) (lf 3244303)) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248542897) (lf 6124994649384040972300) (lf 17248542897) (lf 17248542897)) (lf 1004422578034032798) (lf 3211591))) (node (node (node (lf 1253513) (lf 3441023) (lf 1253513) (lf 1253513)) (node (lf 12013887651) (lf 1035944474608189524) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 8191210135125922136086) (lf 44535388921925) (lf 44535388921925)) (lf 15235375275)) (node (node (lf 1204243) (lf 1026920779659116598) (lf 1204243) (lf 1204243)) (node (lf 11068316684945203691532) (lf 8412697199984778100822) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430150867) (lf 999906875724726340) (lf 14430150867) (lf 14430150867)) (lf 16712130791)) (node (node (lf 1677910037) (lf 7896044216647034552344) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 7674512142180183867400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 52232909840411) (lf 3326235)) (node (node (lf 88521223348365) (lf 8412697168098940895260) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8191147079233580695564) (lf 13624729795) (lf 13624729795)) (lf 141302345375905) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p39521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a861fa84649bff37fc05d4dd3863e374a74fc0fb1d353a763ef87e990d21fa274dc32b01a13a661ba82b08eb7016405d875b10ce1d3403780071ba93a5e07b82669c03013405247e181f63a4a3afc0bb1c02055a036c0bb0eb61d7c43388590e9a1f84036800908613a561c383da9d27019419680d09c6b01cc71a824c9d1708740418e8a9d23012c0554e8f8996177a746c37d0f353a2e0828e8986fa38c2743c4eb01a13a1601980909d07037c25d87429c1f12cc02c8e0e9d0301642194e7f80b2002403647658eca02ea73ec5e1049939ee02680a29cf301640c081568e8701643a147478a7e13043a384369cb7060472d4e778eb602ea73ac05900e539ce05d875b10ce1d340374dd59baa0aaa738c1870f35215e43788570d8539ae02c8e6a9cdf0e941e74e6d8ea21ec26e6cdcd00e539ae01b806a9cd3060406e83190f35382602c806c9bc7016401c806c8f370164704881f0f360aa400980071bc5382602c87550ee638226ffcdff055d399e701877a9ccb09cc18747e78fb21f9a3aec75d0175398e71a82489cc304140aa4e5f89f216e42c14e5d90fa1f1e43787c69cb7016406e82150492055472cce030f1d389607683091c49395e11e83e89cab1c7c42e886f10d9394e22285608e971d2c4014e5190fa2056437881490bf218442f47638ec602ea727c80b1056220a3fec86f0ff9393615d83908f2f21643cb8dd29c9709741f54e498dea16f439a4e4784620f6a722c10903a9390e6fc83ec9c830d4c1e483a89bf303ac6fc487990f621e46d44e3f899a034271ec4d90bb537ee0748dfa9c7702fc6e5479f90ce1e7a71cc26f0c8e0ac271bc8590f2d38d63c7875190b21d42719c181049138c602d80bb1c0205723e2c87b0f8937be06683da8e7f0b5c3cf873f1bdd1d6643487589a6f1b0c38f8d3710a938be71587349c5b1b6c6d48e2b8e3e34dc43c4e299b52389e692882e9c4b012c0514e23850e0b2a708c08500ba09bc70882d70f2a388643487a09bff37fc3cb4e1f84ba0fb270ec05d1c21386e02680a69bf7010405147938082010c10647478fce02ec3a387648e8b1e4c3cd873f0e8a1d343f28dfa9c331d7c05d474381761d6c3af873f0e861d343f08dfb9bf601ba70bc0bb08661d7c70ac8590fc1384e3cd881f0fc9384613782aa9c1f0fd42194e0d87ea14fc21c4e0b830e37d23b7c05b01be061c05d875b0ebe1cfc3a1874d0ede3826035800502a9023e04783430eb221a43d74e07898e0342702ce01017537f66fe80ba9c0721643b74e018ede37fe42c875e9bfb1d846ae81548f6b1d143da4dfb801210ca6fcc1ff1b951dae433876a9bef016c01b80dd030237d60358dcd817637343a64df387b608ac1f64ddf9bbe1e4a6f8c21b02a937be3d683429bdb0f5c0684deb90ce1e4a3bcc8690ef11f7643387dc9bcf038c6f34de980ba0aa4124879310ce1e2a6f3c249017637343c54de5820e05c23b8c771108e1e626f1c15500d637863b58ddf90ce1d323c6c78d0ecf21a43b34ddd81c6373a6edcd8501a137663a2879a9baf0ce41ca4dd58f3602ec3a287629ba709bc1544dd1821e07526e7c34301761eb46e6c8670eb5372e02480a29b9302fc6e3c0c107b53716440884f8d661d263a4884e9b871bac3998dc19a4e1c526dfc29b06d536f643e87328e331b9420d85af0a5509f6372871884f709ec13e86d89b0b16cc6c24dbb84be36e61a783ec8e971d2c4324db780fe0b426dac23d07d936ce12185ec9b6301ec12f81ae9b5f059c1ca4dad812e12ba6d5c1b503d936a637587349b4f04c46d2c6e706aa0db26ccc71f0bde366443647038e0636426d1c277005d36862f686df09ea20943ff851c9b3f1bdc39a4d9d8bd6366e3fe8d9990de208a6cbc6e509fe16c4099852c9b2b1b941ab813906d9364e3808d918e7636223c1c7830fff21843ff4d8f81f20fb23e5c81b10561f2a6c6c7fb102721ec4094d8b902621ec42d4d898dc21c5a6c3c7fb100f21ec4034d8584b2025c1054d838dfa15ac0a885429b031b1c69e4d7f866a0ba26bec68d0b4a11c42524d7b8e621ac46bcc87910f621226bbc5eb1aeb217c43088249ae71b8c31a872b0a5535c613a8273077935be2a88549023135b639285a904ce08ac1f34d6b86d2042c0a1455f87fe157a1b5c6e706d535a608381429acb35946b3c6690cde2b926b2cae30cda2b8238ec7390e39358e05f80c30bb51f4643387d09ac3030c06682669abf1f8c6aec8470ee1356e1ab836a9ab308b42ed4d57819200ba6aac6dd0c62354e38f883310c221c213bc27504ee1b626a8c4d901a1353e2d584aa98931b34369855a984f3154613853b18911c6e39d871c8dff1bfc38d4d4d8b7617ba6a5c0f10452068c1334d49820e05126a3c5ab095d3516092828d005d17fe19886a68abf133c23d45598abe1b3c2ac45f98bfe17f439645f58bf217d439645f7845a099c39e85f70e59350e22685588bb30fe46a145d58bb203342ea4d43891e3506263847a9a7f1b2469ec5b30e5934ee2c08d398e3e204c69bc87b10d534d613c82e89a672174418c86f10610bee17d8d318e3e1e9c42888729a5f1b24696c6950b561cb2695c6591a3d34a627384ef01a1349e42d8d2590f621e2691c117039d34862818505005d347e13c8333057d34762dc8d1b89f2160238ac6db0e29) (ReplayFast.packedGroup 6 0x137c34789271f131cf43964f8786a60f241d64f8589ee161a723c3350766391a7c1c7f30f093e0602e87e51c2a376470c800f05553dfe04384bf0fb53df607580d09ef716942ce4f7987ea3dde2198f759d4a01ba7b9c22d01f23ab26afc05b0a7e21ac6af815c9ee30c6c1e74f6f80723db606f806e9ed7186c3404f698ec61f5c1e74f678b5a083a7b2cea51c113d8e02080a49ec3043c7624f5f8ba2141c2cb4f5d845e043c0e64f5b8d2a12b22c8c5911a453d66061861b1ded18261bb81548c07182439286029eaf08841be81549eab141c2d085c70b2d3d4e0d881709ea3042411381f503993c063458f009e9f07340e881170b2d3d3629c815c9e971cac3024ec78c463b1a7a4c02b02160434225864f8c9e195436c4f478b621cb27a2c37d1d993d0e20184010db13d0624e8f2e9e7f377c15547d386fa1f4c3b882a89e7b00dc0384f0b84263c2a79dc4f70b013ce61aa836a9e6f13542254f3580c608d40684f339bd63c9a798c23702e13cbe1f1872c9e5b1a343434f2b8c2a18d2794c25301a13c9e1ba8dd29d6b018c75a4ec39d861e3a792c0331c113c8e109806a9e430f540684f1f865e08e47574f1d8472354278dc3df0e593c661a580a69e2f05140a6810b06d53c56353861b0d0d3c4e27f87189e230fc42184f0f8e9a39d2786c10702f13b2e11a80631d953c2e01981db00d53c2600b84329e0f136477b4f0586e20aba781c38b07061b626a8c33d1aa13c0630a86869dff186c3314ec985de03647644efd8996177276fcedf1ba53bee3e087989cb30de46f8424b8bca14e41258e5902ad3be629f815c9def0cf43534ef58e460fb2779c129051200ba778c3f708953bbe29a863f08953bb613b82a29dd737643aa8e749dd313242254ee7819e0f6a772c68f06193b8e11a8ee1820e05c276fc7990f820e6a76ec33d1d513b6e346872c9db3354c3174ed7805204441b682a29dab10743488d810c693b4e1bc8dd30ee237c2768c76b1be109263c882489d9f09243c787511ce93b0e3a88e089d631a3c1874ea183223822745c0f904cd3a166f08e088e7f0364177808504da1cfa741c3fd07f61b62740ce091bc237c273cc50d0b3939de1f0872c9cd321b471cc8290bd500f606c803d05ea023a71ac1811be138461758ec29a5b01240ff8d2c872f05cc3848390871f0e3c36883969c1b0abc6ffce13086537de389839e80e701640394de981c637a26eac0591c691cfe18b873e811f02040474d6d80ba37526a2c05d1bfd21ee0438e828e8b017c3a24877842a37da43ac1351a8921ce0438ea090e30c94745486f80be38e2435c4bd1c1921a62d88d6c90cf019c7584861842a39e242cc2151cd1214625a8e80908f02047424845863e3842037c05900dd01c602c80708c5f1b7431742a980ba0aa2048c08101210b5e04282d6836f020c0db443580be10d2219c05f0865118e04384628863017c218443980be10e221bc05f086d0ab602e82ac8563017415842ab80ba0aaa157c05d055d057602d815c82af016c0ab415980b605620adc05b02b5055602d81549087137c242451f8dbe147a291c6df0a45148636f85208a3b1b7c28e42d9810a0b62232c08708c9146e36f851a8c631b74318462b8dba18aa316c6dd0c591c5e3708716907b218441e480990c220223dcc8610f7120ce4308832907f21bc43547ef90de1fba3d2c86f0f491e06437878090572164421480d90b220323dfc8590f7d1da642c87688fb7219c73b47cd8fb61f323d5c7db0f551e263ed87888eef1f6c3bb4829905620a240dc82b1035202e415880a900720ac40147f590561fd23c3c82b0f0d20e6428883e8fe721443f9483590a220d2361c87b0d85207e43d88388fb31f6442248118fb220423e1c81f0f850f1642383c4903b211c40e480f908e203a3e0c8470f811e464238790803321a400c471f90ee1c7a436c8750e3d21ae436871e90ab21ac38f47cf90e61c7a3a0c8710e3d1b0e42a86c2878b1f3c1e240198e820062035c0dd00b201aa766c3a5043a0c841e74dd380ba374a6f8c10500b637c213ec70104f91c76370871c8dff1b8437f4d6b809e35aa38dc6e10e3518de37186369a57019469542bf80ca0afa296c6e50a5905c6031817082ef018c0bb417980c605e20bac06302e905ce03181728c6b1b8c31a463d8dc618f231cc6e30c7118ee371863a8a671b94299452f8dca14ba295c6e50a5514c6372853086db1b9c1b6436f8dce0dba6adc6e71ab5347e0328d1e9d970cf471f4ec9862e021439f4e638d221cb2035ce6300d537961148063033e379271ac5e91c693b1e310802e8f4f21443d34d2d81d602940518d2d04cd3b160318229034605c238bc7010e2d3b0e18d8ec181c60d0a696c73d1a591e86041821d074a0c94137837d0f41398634a84a48fa7087402e837d1cc101ce06f80728f430b643d088690fa5112e033844a9d7f176c2ee8e718a0e16723ebc81f0fad39be06f8e708f2f0c9402e821d0f2e39ba75ec72507cd3aee1bc879a8fd71f643f54eb9805610aa75bc02903a93ad611480d09d6700b42154e9982ca157255cc4450ab92ade55c8669156d1d8602e8e9881771d8405d47d38fa639ba758c0fb09920342757c0fb1d5b132c0684eab81e60342754c4d701a11e5e3cb87d49d4f02147184ea58fba1d32751ce590499)) (q (ReplayFast.packedGroup 6 0x20543f781eb010e348c493882d12223ea4298840b1086300a416cfcb125a19bc40a87ef03d61bac36d8083010e15bc7c2883f1f1e1c544908fe31212219423888c50d1a20a47f3840b1afa3ecc26e88b10bd617cc2db81e7105a165a7f3c7fd106218ac35e851a9a473f2c49687ef03d6021c0408d2312123f9c4888fe9881a122a7f3c8151fcd348e40a81eb1a4624447f3cfa90a59348e40a8083010e3e1449084711fce102c6914fe7810e20540418f8512423d5448d856509ea1ff428d4fe58a0214c27d9c0a11f653f8e1df88f1120e3f861ab836c9fbf1a5c3984fdd8c2a0a5c31b4fdb8e1215827ecc35517ed3f5e38483929fab1a2c7954fd388423f4627f852e9f9f16f42b485ec9f9707ac4788faf85360dba7d2c73d0c013e5e03f81b09c7713fc2964d2389d235f2601c41b12112fde3848167072507ae601892103d6249c08d8f9717ee38ec4628d2311620f0447889070dce1cf439685ab0b523e844848911102e13dc3ff8521081a24b414f8d5a97ef300c490811b0db6020c043808117ed3e5e601892102361b6c041808701021a3c4628e3b17ef215443688130f0e3e140f88bf7122138ee1e188b11a4723c46018921023604fc0988911114a15cc7e54c03980607ac64e892699af1cf4652c6e70e5932762d0873d1f2d303617183bc9807046c36d8083010e020460187cf10da1fcc3c381f111621a343458909125a122c2068cfb1221300e60181eb124e1c8c2d0888b0d1e23141df83c3120e22c447881c304ba0d5c30585990772301678f83ec980707ac49385a102361bac27986c90a02141c488891b0aca147440188650e2a1cf4396866f12071a2c49643ab8c2a1a02148c73d04ba0fa20f5c1eb122215bc08d829110461ff428e84f51236148c20587ef075620b47e589210db6222c0438081107e122448485a508e235f434685971ef63d7c25680ef046604240fd80d1039a22c41e98f908523046c1d581eb122215bc4168fcb1242021c04085eb0b6e0a4442e87ef0912242443ac5a508e2165a1d6c5a7090d0a460f589110ade0eac2f585bd123616dc2f9811b105a3f2c49086eb0e2a240c45288750a46102c601866f125a0a4409a88f085230a4409288f085231b8c445802f0c3218e41488277075a052a601c40b08f2165c39585a51212103449686170c69240e4458243073222c448188f10b4e1c241aa86e702760dac2cb86d9080e3bca43ac8050f1220043f981eb122215bc1d585eb0b6e046c4168fcb1242222c0418087010223c409888b103e20f041e18489120e23144848d5b0b4a21d45fdc46d0b2d20b67e5892109e6141c28e891b0ffa16f43c241eb875607ac28084ff1f52248448d88150b7615a43c2c8230bd507ae0f58cfb1162090c7d247818e12059c2ad4487838616620f5c3ab0236020c04081eb010e02043c287890fe620b46a689210b461c6429589090816121a1d5c3ab12221e042ba8fa497df10846b94781875624443758bef0e2a217443288290f02335c5fb4781875624443c0811b010602042f381eb83d62fde67d88b097df0eac48886e5111602040428c0d193a248469185b70b7a179c48d8c050b4614042cc859700a20fe4084802f194a2fec5f7827f050209e47a886d917ee0ecc3848c03120637941be8be2994b042402881fb092e029405f80eb039a0b9c6524c059116020c0438081010a3f3c6024d238756244467d88b119ae20846928fae99f704fc4784cd79b663e9264ec083010e16ec2c2881b11063eba602ccd719f6301464e852b009204240fd85951a42348c0e982df1c753f3e04180810b4616bc2d88c05193a01240528109017e073a606c3ab1222137404380810816117c22a80431f9e14ac38c85a30b62157c60680e901493f3e2f080870a02100427f89210baa112c2dd84cf1a153f1e4908fbf8b7616127d4c083010e13cc2808fa88757137408d856f1f9624841d58fbf10450eae08d856f1f9624847e383aa9f9b01fc22f4fcb8106021c7c284f7102e3f263ff851c9f8f15bc26e811b0dd63f1c38a8fbf10b93f1e2f3856f1f8e21f47d74fc789ba3efe3fe85230816137c6be89089f5f1bac731c6a90e610eae2b7811b0106020404285ed0b6e16ec2de89211236141c7df8e6310ba1e043e387fd03e2147445886c10b4e0eac7d785989cc715bc08d86eb0db6020c04087151f8a07c445885a70b3207ec731866f1259398e73184dd0e46137c484841d095d3f163c4871e9f7f3efc7e1c8b107820f0c48388c511e23f061498d5a9f7f16ec49085bd1236141c2db85a70b32070c48383bf118a23c409888a50732240c7dec2931e71398e26f866f121224b42d286e31cc53eee205862a9f7304f42984fb78c32185c0174fb589ba17aa7d9c20f095e08f426e85f29f6313ac2554faf8386241a7d6c5010b2d3eae362872c9f53161c4904fa7826614b27d2c8a5027223c27d1c66f0e293e8604180870b4216a44908f8512213e7e36386829f3b0b8c3414f9b8b4a3e3c4844f998c2a18da72ace550e293e5e39686e711e13e5617183b69f271fcc40c4f918786231447882e306ae0eda7c7c08701023e2a7c6c34b07cd3e2e26f8488875b1b3c2d385970b32070c483847112121c2448183c906a6020c04283ad0f9a1f243f9870112661b6c38f86c5010e02041df8489118a) (q (ReplayFast.packedGroup 6 0x439636986d70505438e08a810b041143861ae83b8a1bf169c10750dd84d6436e19382aaa1b305240a190d78b6214aa86ac021004e00b4690852ea1a71a8c30d865c9d2b0ce474a50d1892e433e1fc847aa19b15fc0db50cb843604140ae50c981d607dc0514407880e1b62863c19f02e5431618f82b0a18716942348f5ea18318048048d28a17f082c7228f66a17b259c4e7811d14f942ee454811d11a942e603180d092ef25dc3358974a12302341e19090a16f1bb438a50b589fe42ce38486d89dd3116c774845ea16316b43034e4b8e46392a857c22b1ffd42b637587148a2f1af428b862ea1430f0c85050ab8e5642a610582090092029a853c471095942963098634a147185416e8682a143023484fc7cf0fe6123284ec7090aad426e392872308d612aa84cc5bb0b01425e0ca819b0be5425634a80a1061d424e20a8425005d42460f987830a413ae600e8eb8a11f0134055508d87ce0cfc359508b90662132844c3c3107d3cfe79f806ea10f01fc16950858ff6420e4038542a103098c1f44cc5823a416263fcc7f06f2331283fc73b07d141f626f8e68a0f740042f6507984c606aa83bc26307d941d6274860aa0e734943995071881a18aa837c8030a3541b62d984aaa0d71a5c344506980fe111422d506780fe06ba832c3c120c706d438f87cd1c812ae63828ab8a0c316a471d41f18e3e1e240f8505f8ae2417627b851ca0b730645de81db1835416627a85670a39361e37e81510ace04742a18d870a39415e280859ca0ab1f3c3a486b0a0a70d2c75e484f909e1f3a828c7cf106a18aa7bcc4bb1ef1413e78a8684a09b1a5c825ce2b0e6541263929042a08f098c7cb50458f861d52821cde507d141062dd8582a07f095c1f4474b8e96147281ec34b07d940ee19f86b49f933f243a05039914a146a72ac6db1ca940de6f18de102a940d613f82810db140ce2ee80bf09e140c625d83f508723a7674e8464a05f03ec278502d897e0fd43238438a057191c21b5029820a1d7a813c325044a3862812c13506dd32ae0249022995332a42f185e9195532a667f85e71951408e0768305014d408611883b30399407e3798732a03b03dc80dc22b01a1406607b9017845a034280ac32b0606404e13982e890f321e442d5011887a00ba804c0632011121e2838486a01f1d244314f659eca10c20c4cbd503122ef2728ce510b054036344868d08f5402e4088756a013019c2ac500781f203ac5e94f75896a3dd421b5005809e0522801c659057d4006414886c9fff0cd40684ffd8abe3fee34686829ff304040828bbe9fef04540ea475f80b61d7a7fac053005d3fce30e87070db13fc61a6869501320c3a16bc31704da0bb416b4fef898619042194fed845e043c0bc4e05842a38140ad4feb876635fa7c1c3c3011a12347c181f09fd303b40534fcb87a20d741db4d279a4e1cd27e3c5b30142083a7e1c32f07b533ee67d83ec9f5334943984f918b7a241c5f38e79878e395a6d0c2630b523ea267dcf1f0c152f9e2b18da092670ddc635492d8c1e18b2493c4f50ac61472490c64b103e20ba483c4f5120d24462f689099052220a483c5631c921474478c7ff10fd2316149836a826304c41b648b182720db2445c5a91f1119de2d4852a851b141c2cc414d821207320a3c14d003a051a0f5c28d03d63f0a146c28d0f0e07ac4588083010207c408d8fcb11e21b441b6429f884218d2146c677051a21b433b87a9051a020404286dd125a23c430a8637050a0a7c17f88c4851b07ac458888b07860f0446288f1120e3e441ab82e306da0dac1ea83bd009e0a34084802f039e188423c86868cef07ac458868b125a1b74436868f078623120f5c677124e16b40f589330e72222c7e346778cee248404180871f7e20643f98feb122224b430a8635081610744218908922319dc490808701063efc40c87f31fd62f9c488808119f616cc7f4890899f707ac49986e11fd92f9e04380830cee24847df88190fe616c467d8087010214cc205841b0916242233bc1eb12661b842d386771fd9240e28087188cef240c3478676905b14042954677905a169c44588c517ce0efc4788907025204ec0e183571ab60ef413986771cf200ba5f3c6dd1a622314391882d0106020404282ff05fa0a1419f88f106d60fb41f38d5b06b207fc0fa8d7f17cd20b62d381eb12661b844168fed8e761cb27f5cf8f0d1a2422416c82d010e0204345868d125a2424245840d193a2442416c7f30d1624b434786dd105a23127f1c0ef09e13f2e0f58d9112653f1e12e8fa98c1618141f68f1f07d1348e3e787490d6d246e3668636914b200c436482d9fc61f3a0f5cfa903d62294488882d193a248404180870b5e16a448489270ad23efc48d881909fe1fcc6914fa983d622944888087010214cc296840b08363ea448488190fe6122a416c82d10ba3f2c49686eb1f453ece2dd85ec993b168c280852c914b20b442e8fcb125a1bac7d18c9d121215bc2b98927114a3e862d584e91f37098c39e860a993b3f2c49681eb0db6020c0438081081a122c3f687f310261f3c7c289211f3615bc4938fe3118a1a3c64e4f9b8102021c7e5892d081a122c3f887ff106607ac28d86bd11e218bc142836e9a47021c040852f0816122a601c5af083614c2416c8150fde020c043882d1f42249c7cd8fc6905b) (ReplayFast.packedGroup 6 0x181a8d8c6db0dbe2a028d7c699203d46b611380d09c0b016c70251ab8c8a370261ac569186946a641f885d2159469e42e8714a34b08f41f251a386960c4a8d0c22707d133f642f8714931b15a44c64ca9883e12ba653cc33189e179c62a4c358d3216f46e04c319862178c2f48ca90a3230d2618cc3119fa1794653519f94c60f044e74c518ade158c5454c318a3231442f28c30a28f15bc2b8896aa17f16b485f4f53846e3d4a779c2991de5092e10c824a9bab03846ea4ed7820e3b5a047c0d9011d24863348920a2471bcc8914e7f81c239fa813c05d204d40ce26590329eeb03847ba4d5f8446357a3e9c3250fa53d2626b8f489cdf0c647374dab878236aa0efc68f228d040e08181dea19b087c86650a78b4a429a85ac6e521693d361118f4ca057130c815501d865e40726c3c4f51b0d18261108608a33b12fc232519b897621ca437c32310dd21ae02f886aa31b169c8c64db58b4636d28a7c233229d44ce1199132a263418489851098b664422851c68f2145431e11490c69d2b08d474a51998cd224b2801c33b2005121e2d3848687571a2c1d547398e721c5a2c8c2330b2134d61998d34a32f012c151519587f214c28c7c6470e8946360e1859aa317166436b83bca31313648c3c33701a1461626f85ea9f071a3c34588c29c9709748584db5838645726a8c7cf0fe61222444cd3105fd1fc61ae83908f4746248c291870e56020c043808109121fcc413868f116a1fc447387a30e3623dc2b485750ade237444a88d70a0e38ec099852b023622ac2058f828f471e8c19f87231b6a17ca3f8c7a30d1623b40438081230a12243f6868f116a34943f888330fe6461c39587230106222446b840d1aa21814131825d112a22ac08e8f829aa31b743e7918b05e61aac31848898f461a3c45a847d230e0cfc444872b0e46020c2808c9d0cee046c028840b08263e0c455812b04ba392c017860b0c0a08e431184ef09ce42ac6a88fff0b261a228c2c68b11da461c04380810d1a234426f88e7231a1fcc245840b081a461446b518d91021e8c35684dd230e1cac3918601231716dc2e388dd0dea1cc28c3d18d2316239c391872b0d1a23440438081231e20643f9848909ba182c36e91870d1e22d4436825d078622aa8c7c8e12316239c8c788d70e561c8c04180870b0e161427984f90b6e19dc8b488dd0c0218148c9c44d1a86464684e8de4a30f1a34468872b010e02043fa881b230d463e8c48083010e3e1440c87f30102122c206918d8d1623b28c5c8e10106021c8c588191f7d462e3f98f8f23131a3446847a98dba21523d1c68b11da1e8c334866f03d61bfc47b47a38d1e22d404080850f460bf41e188ab0d1a23443958723010e4624473825d0c16137435b87a90911462626f8f8f0d6e1ea63fa88528f471a34468868b11da1cac04380810f461ea440987f5230f122c04180870816103446b852b09e614042c388e0a30b140433b406d80da000c0088f649eef3ddc15651838daa198a8c0c6150d1618da806d00d0d0545fe1bc8900a2fb0604332517b81be1d12750c379030e040401a8ea102aa02d405682af1bbe3822750c0350ee635746ec8753055e02bc75051798dae0e528bbc357077145d61f884349e1b05dc78681b0a2e703bc05447459eee1d128b8c4d922df08e42ed50c584de43128b6c04f02952b46337866d15a145ae1e18a20a2d316a4296516783262dda8b2cafd081a2b928b1c63121161aca8b0c0b9016e0aa43b8815aa2bf09ac19282a89ec703a47b1515d8a0216628adc2330299456636c8e8322af187c0174dc18dd6370439851558ade39528a9c3bd07b545460ca80dd1c11453e26885930bb54536346862108de1a028a5c6610cba0e343828178a29309c415f514785c60c32490c60f125a1a644904e679cce06da8a2cb81030e30928a1c5670ad615b457b490f9f12099a486d143121e15a448651438ade159448a51418e36229a86dc64721b544fe2d9820ea27b16bc298513b8d921b142b0513983ee029289bc4f70a3544d641185f2a00340042f951338b26073a898c06300ce156406480c5193a176a897c223225b14fc0ab512b8b4a12aa0efc03b03be0482894c06700ca1c14331512786fa2162892c26b0551448e34c8648908f11f4423512184de35b270ec31f1c39447e0c2821504994476011801b0dce1b940a450e18386438288dc7e31c2a357470c800d02ad44663098636a22f1b4c366855ca22b1b9c69e51138c1e18aa332c3251d19198633286cd0cc144460198df4a21f1dac0aa510d8dd61cc2885c4710d01442634a80a1095d40a610d90289eef005c0038f76a20f046c882c23d034d440e2058458a1ef018c03090f6975f019c0318061175e061c644510189ea146a87dc0c9018a019c03185dd21f6176a87fc06700c613fc2ae50fd80ce018c0308bb5172e14ec5d750fb8a0e15725c3c18b170d43de60d90f7031e43e60c18b76a1ef018c60d806116f72e1c0bf8b7a983706540c8818718353466158877102b9341668c8d050c86341a68cc6450c8e346287acfa9104138e671c8882a1e7169c0e18208a1d743ac6c150bba176224a878c06500c60d541ca50ef80ce0194876c6130cc543ae40388209cff1d4c3f18e7f086143a633e867f0cb93dc610b8f70a1cf0c646b64ebb830e3aea3a2c7450555)))) (q (q (ReplayFast.packedGroup 6 0x10f422e4a3b946e28ec2b389569e6315747988556a62b1b5c8f981c326294dc67f68208a6df070c2ce536d8de62c3a98ac6d7262a16729b5c4e908ad3e8e40188651f454da6383865ea6cf4cfc1b552eda5da21529b2c6f51c9e1cc29b1c6f50dee2ad2728c6f50b8613e47288730a6c3030c2ef535f89ee13e457644ed89da1394068535d8b6214b29adc9a90ada2c129acc1c324514d562b49354a6af102c22d5251a4a2294a9aac57513354d4e2b48ae8a6634cc48565351814e082a9a7c7050db2455e30e9156a69b187c15a8662a697170c8e75349882e14c2727ce4f0a854d1e3608582a68b13dc8e7c85d10b6205469291cf0b054d0e19f82caa68315a42b78a2ca107420c42d533f85120a64017533d8e0e0aec30e843f0cc5122e044848aa677046c7cb5339888a1152224c4490ccd36be3848daea66f142430e925ca66b01fc22d533390264b22998d24910b94cbe139836aa65b0544647532b8ae615944cc53299012150a839d07310914c9e04e913e84fb1cec13e53258b6e38ba991c1b3041124464888734a64300a4984531f8ac6485298ec6bb0b054c6e26f9000a63306cc2c15317850a0daa87ad0f50bd9265e2dd85bd132d4c56236929ca6270bcc35953118876102293cc41b251d175e26885d69d0f138c7434ea980ce3aa282bc5b10386415a72fc4f90b7249e472f530f858e1162986cf4308954c2e2ad855d09aa176a984c20904164c1e0248148a60b030c2ee5303a05e1172980c11302e94bfe42985eaa1d743ac2f552fd819a13c297dc43f0cb94be628492f7887a102297ac35702614bce1ab8dbea5e30a6c31c52ef8a121b62975c5bb09ee0d5c2b792eb102e21fc8208da903660f1c8bb52eb8ffe4bac28e4d399a724b22976c8130b054bae08d836ca5d3205c3ff9136a5cf16f48e448539052214a972d2c725c701341064d8389f216e46c152e1884a18e296fc81f10914b7620e84a4a01f4a2c80791dca5b713742db85eaa5b3184c96952cd8e0a4b3296bc44508b94b563098638a5a7111490952d18e0e4b32967c5b722194b3622286628f0b16ec3c29098a5971fcc40052c989ee160a963c209041a03ac053504189ee4102962c29d0c794b0e37b87329bcb37946a152c1899611a425252bf89a2177295ecd0f1962179c68952bba53a0eda95cc06300c206b295bc06100ca0b4295ac39912c54ace528839912c94ac61ab813f06d94abe2de85bb15054ab61e383e4a5574aac4b2856d15094aae2ba856912c14aa62788458a54f08ac10452a59fda069a951c0a7041d4a8694e83b8a53f03b470d529d86c60d94017529b853a18e286bc4ff21ad4a6627f852a9a3b16e43c28d1ca52f38e439852958b7a1bd4949ce2b0e614a462de85691c724432947c5b1026614ca946c6991af539363838e4ca07740ec1f547f187a21fc2945c6990cda1ac28ecc69123b14a262de85691b814a1e1618660a50b06cc2c351f989f247e2941c4df011a1222940cdfb08b149fe2de8db2a4fb183c8cc882f106a349440f88632392448c29b91dca4f70f441f45279902e20246c14fa990aa1bcc34c85bd1f5149de0d99228a4eb07d40e7527382e21582938c5bb1c5d2bfe2dd8afea4df1c1c30f86d8a4db170c2dd8b08a4d716bc04e8427095d49a66998714a4cf0d7485a52658b862c12931c6d5076d49862058530a4bf18641458636a4bb1c1436c51598e0e456292dc5a30a02014c92cc04f0a61473e8e78da8a4af0f541db4d779aee42b28f6d1ed0aad41be8378836a4ab13dc929c4f5160536b62d98daca4a30e644b3524f881a40e2926c23d0c05492e27b9038a49310347f3522787a20aec913524780fe1172922c08d03e5490e07580a2a4831b14363865ca47f14fc5eb521ba43620da91ec5bd0e6148ee2b78a96a4731c1c1ca45958b2a1b6281cc6df207148de1e38e2ca46b0f4c06852338e0a48c62228556a45f098c3024407880a101a916c5650ade2c12915c4d301a148a61ae83d10771489e38387f0a44b1c7c046878903e522260468888a447023443687f50915488602580a4a16f19ac85b521f898e180290ec2970619486e4018522a433143c0e58598a42f0f1c1f348a5914a148a90ac40d2201484e382865ca4230d747f9520f875e1b62906c5bd20f5482e1fc8456a4131154023845ca40f089c11583baa40b15944fb52038dd61bcc5915201876e08c40e751ff9aa618b28fec09f061d47ee8d081cea32346442ac51f98b8616028fbc6f50b8638ba8fac9091b6546560178143232935d62f68d750e292bfe2de8afea3e716bc2138fb8a3e304240a151ef8db61b7454e4785902a1e128f6c6d30cb947ae284802ea3d3059c2ac51e794be0f044e551e58e0a155a8f1c4e91f4947862908803106d477e285802ea3bb19b485b51db8da61b342ab51d9883a42928ebc6990cda370a8eac22f021e073a8e9c66f0d654746073831b1b9d473e1e381b3077147367e281f2a397183c3349050986f090c61b51c98de61a64398430385a20c0c16751c7864a3aea8e2c4f72131362e27b90990ade362c85651c3805e0d948e0c50b0db1363627b8f851b1a146a583c5c3160d46fe0838394994f142c0b68fda986330c465351bd8ade148a786cf0d035d46ee1a68312a373200c43290aca36f13ac07e51b588520a8431d51b389d2) (q (ReplayFast.packedGroup 6 0x19c664806100c632240128379118e3b7c1c78cd907a20c0c6bf48ef818e231446d85bd019203142ee89230ad201944778ccc9253061c44948ef8dd2018c49288ef0e0e231c475853d1919249632391aa91d723ac6d483791c9d248e38d88f4922b0ddc6604913818e16f42dd8912921716f444d48fd89be242a475c06500c623961bb837518d9231638088f5118a1c1438480c9018a231c47790090b6e176c416840b00ca018c21088eb0c1e19ac315882f1a4a367c46ac37706ea31ba462c701018e018c0308023003623d446a856f118a224c0a49144918b018c030889d8046006c44e48bf84ae06ba457c5bb2689031e06388e4913b06bca2081ac8c9b019c031855c818f031c48a806700c622fc32686d70ab9193638d8929018e245448688fd0732227432689250db622ba45fc71b1252031c48a890d11fa0e6444e864d124a1b6c36888af9b7e23141b58131124622fc14288af199746641e18d52921b1c24878464d818e245430d9128818f23940638925286e23940328061121a0b3c14d892305a20cfc063892500ce198434b871b12521bbc1bc866f23a6332c426853b19f9031e68380c711fa0194030864d059d341e38d892900ca0184335892311ca31a614d82ce923f1b543668394818f0194031838f078e243429a871b1252032406285dd0c7e032406380670d32475c35385390a76341a326c285121a1c6c49486ef06f2239414d89230c1e18b44178835103e218c326853b216d243629a871b1252032406280bd00ca018c030890d113a15b48a28b950732065447e8c6111ca0e3c1e890f104ce17747a886cf040232342cc85c3123d2436634871b125214d4032806300c205ec0d781ad287e2434a21944506ea50f463e544580c6019401288fd1dbe0d541c783d118e223146bf54438046006ca20c257029550fe0318061035a04e4472543d87ba0b42634c53501920314033806500c631a463585370bba31b2a1dc4f50e971d2c38a5439814a0c4aa1bc8fd286b1c1c8785433867e0f9aa18cf9d05c6498a7cec68f1f394dbe21090a492431bcc4904d2d8e4e34b2737c3791cdd3d6e0508f5aa36b169c9b74e4b8e7a392a8c5c6952369429e34690a68f1b16843c6515f8b4e462a416c5a31059431e08390c6a2371b7483d4dfd80b637f26d0c73d1b4137a618c8de88953016c88d44a789521cac2534f6586ea457a6ffc6471bfe436a73fc1811cfe35744308015000a3d92814c083205150be2f589090e6950b636e883e868f0d341a380d0a85716a43055429823a3f22a13c6ef0ada1c52a12c0fb07d9508e31a925f212550861ad836ca83f03e471f541d878220fa3c1c4f7023a14743c18daaa8370cc480c541984ca0faa94dc07f02ce06b2877c36106be1c1c8778613267a424c94d93a690f321e485654178b76367aa0ac0952375504e9d393b2a823057c1ca540f8d9e1b4408c53eba53a00bc09181bf0a164faaa06c0e9014d502e30b84190c6950269e7859ca7ff169c9ff52a5a54a081aa03c6d50d9a0e4aa02c2b305054db6375936ca807195c36c4f6784ba3d9aa00c4f70a414ffe9c2859d1ebe08cc06853fd8e0e198a9fdc25907d94fe60b281aea7ef140428281d4a7eb089c0ea5005841e082c0849004a7e701440a453f186c20752581d26d16062c529f7c02f037e4a829f6c50908114fae0b08118a7d30754062802ea5df1c2497753e794f644dc54653e58b7a39a2974d2e923892b5e2ba8ad68f1b171c14641218f1a04828e0c70523813ade75b82e8a7c7176c8a793e184720ee29efd3a72165462e0e0918aa167141c85953dd86560cc434153db86560ba29ecc697078e370a9ebc22f02e54f560298634a28b45140c8817f17294f4e117810f02e14f4611881d4a79f0fe40174405880a11ea9e6c063046a044c8f58178a7971b5c1b653c9872a0e4411a8172a78f1cd46cf9394a6c302fc9b0536d8dea4db29e2c6d50d9a445c098836d0aae08dc0948170a7874afc2ce53c1837208241148118a6bf369c1aa8397872e0e3a929d35f24a62bc29dfc1bd0b314ef638393a70db14eee1fb93aea7730e549dbc1130db14ed69d38390a7671c248e053b1825200ba9d7c35906b600ba693c6eb215a0f1c69353a786be4e9a9d6c237035d4eae0b081a6a75333e43978d12a74f0d840174b038b7a2c0a9d2c1710ab14e8e7248b02a7431c2428583610db14e7e2d88d21005e04ac296539d8e6e407c58d85bb16414e6e050906ca733059c1c753978dae0e429cac6f3158926864b185c312c1265e4cb89a10b862662036c05f00d94e4e38586d8a723169c9c7c1bd0b394e36085810d0db14d8e3759362a7170d841c85389845a17727adc5b31eb54e1e3928208a70b169c2cb5383812a082a8c5c50f0b313b5630a868f05c61a0c34384d326f63b5436893830386169c8c583bb1e3a43bc7835383a7060b8c30a868f0d0e1a0c269937b1daa1b448da909508de4a7487785fea7070b8c30a868f0d0e1a0c269937b08f6009c79083bb037603441a3830f03ee0f92790c3d31e414e060dd83baa6ff17fc77b83e4a6fb16b47c44ed5877a0edc0dd81c307a60344013847b1daa0f7c84a537b812a0d3418753798096029a9bbc01b004e0184033842b08b528b626a845c929b28b42b28573129928b6516856d12954dd6382865ea6e7) (ReplayFast.packedGroup 6 0x1bfc3468a070dd61c8c4ef88491a4a1ccc1e383e907ce1bfc5038bbb13fa40bc26490d3139a1b441b54bbb859e01fc6a5944893fb0d241a786ff140e031c15d82c513ae11741cc84431e5224f24efc34113721bfc5038a0323a60cfc16582b9288920ee375884b10fa474c41d873293732734142829b14065134142829b140626e45028723018e19bc5dd89df078e0f9c19f82c7069e389416089fd0cc210fc99f861b1b292eee14d8a0305120a64142872b018e42b442e88310c361a343188d9513ce102c99f840d13de4cf4690853113ef275c09c83991279277e14d8a030cde0a2414c82850e56031c4ef887d106218c4205868d13ce103448d89ee93bf1bac06387330d2e51044eb861b0732365449e933f00fe10fc909845b13ee104c2b289ee93731c8c713945110770f1ca19434190762734142829b14064b2c8ae8a07068228144908e271f320a941e3837513ee275c384835507210d0614d8a03050a4b2c8ae8a070cde277c14989b919ca0d04679861b0c7e031c6ca933f07de4cf44eb8399127a10fc03f92131a1219745dd89f70da239d4458874d13de1f742b28433098237026cac6e706b60db4092938d127a1c1ca234cf385260a2414c80c72882275c30d8f6b0d060e6449e8db700fe34d47f08125267e4f3c1ff845a99cb0a6c501828525964574503866f13be33cc142829b14064b2c8ae8a0713be186c7b586830536280c337828905320a4c063944113ae0e6449e8db71a6a36547f089ef024a4cfc9e7914d19ca10344f352cb93be0a6c5018285018e0cfc16092cb140e5144502866128a651044eb861b1ed61a0c1cc83ff202a24f499f81251fc1514ea288a050cde1bac66991d3109621244188d250c5a1ccc30683750cbe1c1c4eb54518d32466484591d293bf0a6c501829305120a6414289df067e0b1c1a78e2513fa513650392cb8dfe1c0c50289d722c724841ba8e2693fb1a5c8e9866f109621248b188311a4a102c8cc9451221a281422f845b09e2111485389f70b8627f24efd15d140e26e437389df2596030405f807d0d4e186c16882bb0cae275c1cc893d04be0f941ed83570db24f340d752cba89a26e24efc6dd09b2514c1e38ebd07ca514441a92cb13be0efc3e75451a3325142a29ce2728a31a8c502544d8dd61a5c063944d078e3c8439989df10fa513e1df942ca89b031c1f2944d01a2099c19d8db6a89b032c12982290d4e24f41cc89d728970aec1c75449927a0e3ca23c39913ad510634b8699140a0aec383861b0cbd49f638d8a069f3319b493e491b9a4214aa41dc91b140e3e6450194410cde20ec19f834b069226e448d8a070db627341b58d5b06b2277c17483bf107e212c35986970d0520ee7cc8a031236281c41d944505925124a2389d6a88b281c337944528933ce44e65445940e1bac4eb8399127a27341b5836f1ab61b5c368811b027227bca2283db1d2a094c11c823107da1c942cc89fd09ee1d2c2b2855b13ed51161f281a505a520ee48d8a070cde1bac36d80c10196511415282b9067228141f2860f0d32099c4e6864b06d60dbc41d883906a204e4418885710c627bc315851523b95116164944913ae0f5ca2254499236281ca23c39900fe24f2a22c38f1a960f92a21c6971b85510636a836b1399474625b822523a150fe129943d87b20f9290bc8391101246e90b8a031236364290bc6ff140a183c37986690d32485c19f86b3109a212441e8d250c9646bc1ba89cd1e72275a90bc6ff140a1ceca1e8881242e46baa1ec6990cd2183c37988390c960a9416554378696077a96fc29b1e714b2e0638fe11ab645dc02782890212089c01781cf0a1a46ae23c8596a2f7142c2ae515d8dfe1cec50283e722830f1c713d1af1c4e466287ecd1f059543c612b83e4a16f039c25b8dce9fc7014c9e7449189223f8a731c82310fa398c2f547cb8f96160a7eec56310864b2c8804fa780c64a84087802e9df30c648bd4ead87721b2c69ec68d1a793a8611380f91c0d39ce11381cc9bff01647394d5386f2374a683c4c11e2133f607a806104723ab266cc33301a1332625d83f508610a0617482810d01330610d8156993f088c77c4c898d1e3f72613c6150d0524a626f8d98853f1a2c30a829e92270f740d3490b8b464572475c41b08ad237e96f8648919b1d4c70448bf8c363e7229ec6451ef106a606480c50bba0c0c063806300c206a40d6853d117e45042b59144917f364448e453d80c601840d6853d113615d48a2453d80c601840d6806700ca15a48a2890b21fa34046668c8d184e249475041a98046006c0d481490296018c03088be8353236c0d48913019203142ee853c91530c941e7453da1fa1bd438d80c700ca018c47a88df0ad213e46668c8d11d6231c29e88a9026624a229ec8df018a008c0eb81cf193e06d491488cc8353031c06480c50bba019c03280630046006c28085a30b32322438d88db0dea43f447a85691a023334646853d11d6231c66081a9028533060318c8d11de07d44498181195d322606385bd11b531be0d7814289fb040427e854298db130c1358dfe9247118434041a9818a018c030802312460f440d44baf80ce0194330492380ca018c1c741a9839a095c09981a891df16c47d348c589be23e2181c0c7118a236c06480c50bba16f44778303175e224a181c17b00ca))) (q (ReplayFast.packedGroup 6 0x2a1246dc6e711b5516e37b83c90782412aa2bc68f2837186c3414f478dca3d1aa09d38d005d50363728391072a08d49dc90b502e54f867bd915ba2b6165a9ebc33f23a54e5e7f391a6a63b1a5c35851f1852e1a4c31b51a581e2099a8c6d413005d456626c941aa0b711c48c6500b89b213447b54f5584664f82792d3a722b13c8e25a84b919cd3bfe395820a83cb07947354e6d8cde2822727c4ff19171c240b3855c990f16ec8864c6f8dea393c39a4c5b89ea1bd472485bd0ac6393a60cc72b061d246e2d8891a80830104a064c0589fe1e025d9d0610b522ec6028852a874f0f241a983a68b2b16541de4b9d8dbe257a5cdc6910c792e56084810d0b312e462d88530971f19a434c86f31af52de61ba8b7897170cdca0f4b85846e132c1f28ebd0bf6352c10684911d7d2e06658818f18ad2df658789b30ace2bf25bcc325055d2dde236840893fb1b3c9cb489f8c8a0c94706480f8e0a4d344fe802e901b130c8c7478b81aa01ba3b4c2bb059516462dd8d2510264c74398457b8b5e14ca289c60101f21812127c6df107d063677f86a680af4f5c0c6805703b7060c0ca81991729035e0148d7e80d700a40a1405783b6178402b80d7049e1e3c3a8818d047a1cf42d4806b0c1601449eb80890102104c210844d1e4a06bc28985e1049e1e3c4068591047a16a470a878b0e7a18143b4820b0466144c2f08591047a1cf42d4860b09de181440788a1113e4e7c694831516ee15ec33689af06920ad43308f1d07d52dde5ca8bad1766085425d87da901f19bc334857b175a3b0c5d94769927e19bc38d89428b232e645db945b1761076e2f0805701ae093c3c78751031a16a439e823d0c0a182c9eb80890dca17642e385930416076c49d8591127e113438e8f25128619bc5cc8bb70a762ec22c8c68b1f1114f69c6814283b708f40c693d7035d063611e873d07d21cf42d48605046e018c39e85a90c1618141f6832f1d5d040e81a82e880d701ac0c78102824308c41d98f4e8207035c9eb805701123d9c03585130bc204840c6823d03621cf4127878f0ed2040c2d4860503b614f45c2418d8bc2035c0358057031a093c3c787511e4901ae11e873d0b52182c39e93d700ae02247b3823d036216442d480330c0a01ac11e873d0a7a076c6128c19032e3c8a035c215030201aa2c8d061047a203c29e8591089a2df2407c5a90c0916465c08b77030a14ec49d453da0c216a411b852d0a0a05ca0edc5a903b508fe1778317068507a681a8d7e83cb39b41a141db8c0a16442964057847a1cf41f485a90e7a08f40f2860504720f1c5cd812d0272515c26585b703d2075c9eb85e10a2613bc22681db029a40840e7913307a60f447908f551e6a1c74716806500ae08fc453890502a2247211fc0d7047e2e546438c6b191e322c019853c847f035c0408b7917322e3c5c58b891722191418f83f5097610cc3f18e15101e386411f857a96f3035c63741db847a1cf430281db01ae178462d8c0516f22e745c28c6f832e3c94805857a980b1cf40318c0498b71cf411e8605078e16dc0f48e2c973b035c0c291a497371cf411e83ed0bc2035c9eb81e500a22e745cd94570b521cf411e86050996076c0eb80fb18de3c943a991f1101e08f428983e9065e3cd462d905b18b947c6084814307d206bc72bc32f1e692e760eb817b23e22e72637c5a90e7a08f430284cb01f6395c197945f02123cd4637545f9e6a2e12a2ec0c504664a825cdd457047a079402881d727ae1784289814f17360424637545b8a7615da5cdc215029e01440ed80d7173a2de4126878f0ea2203479285770a7611345cd51a5a23e1e3c3a8880d1e4a15dc29d8b9aa0b71c4c2bd4b9d83b6075c0bd8143020e2e745bc4ec387ea12ec2194c2d878e46925cec197030a2e125bcc0d7173a316c019821503023b0c12641e5a2d208f406b93d7036241840f281db03ae022439e85a90bc21414302859116f230b401981971c121d4c3c8911f049a416c1088172a8b3044c0bc5457847a515639e942aa8a70d4c1d4545184660732a26c23702ed43e60c7823d183643e2a24d0f71119511e1c383e4981312e42618c0882430404090544597962ef45df8bc50f422f1a0bec02d00565112090c21502fa079401d8121049951161b38e82a8670854a195441842a060ca19cea302a92f7e1ba8bdea7af16a439e823d27ad24561bc8914a7af114c30552fb92ca16f44b052cb821e4f5a6b4c0431ad149f60218148a43f2c7457c856f164546e626783ff089545761aa804f06d942367c084331f33004400b8d6c9e53131425c85ea984f1a2c6134efb88e23dea6dbc69f0b7e1cc26cac10702e9342611a817699e7172490f859699cb059c0d74bbb80a63acc1514a3b80fa117251bc0530545281e9d7802f024a0db2502c07f25ad27f630e84470cc527de27a8565237214724f3c66f13bf1b7472a86b923fd275e09c852e937326e44a8856f1295255e51b8a3f0ae2255a4dcc5750ae628c24a6c94d147520ee34c892d1c4e20c41e3884b21190d061ba8f651df60e7209ad27d06821a2c09a8a05068226e4501860f0cda1a64391883b0d1a20c44f3862b081a27344f7836f1e7227da09ac3410d160d044dc86ff140e031c30d89df0d2e51044eb8399127a27341b5836f06b23654368813525f600ba4efc3411372) (q (ReplayFast.packedGroup 6 0x53c60bc8bbca47f12e45ed51259e3a48fa63fc4c129e22f5a1cfcc7f178a062c892839f062e0c745e38bdb1992458633e8bd0a24b01943f187e71aba1d5ca64815902b62f0400280ad0442088c7048bcb17ae2dbc19c80f119fa3c74702cbd92a0a2f4a1cfc18b073e2dbc06f8e6b0e9a1dac0ac815b002a02dc218439f83160e7c25a80e7086200447028bc1085e2f621cfc18b17a6449405b84c30982056c3b987c3073e37dc3758d7aa24b3c442298bcc98ff062c18c837904d644948b087990f3a35743f38c7f02b1439e070806ea1732f54217c0f100c2540c008801707ea2f44a8294fd09a642e4322842f178a0cec75a80d1177a08b45eb85e30d5e2f24a7f87750e26062c4088578a17303c403084b5086e14d429d8537177a2f5c11481a3259642e48ac8f1d177e0cec5e48bcb043a2f1407390e6aa07540ca82c6a917b5540e07884b529fa10cc21886450a7614dc5e28bbd17ae0cec11484d9217154063578bc8a9ff03c4030833122b240740688eb517ae2f2c1138bbd1ff20ddc64f54fd8fca37643578bc9058e2f0c1628bc51eca53ee1ee8bcaa9f301743b28d6d0fd6005c2325121810a4482a7bc10f204153d60428087178e2f442638ffea9e71aac5ec50db802e436aa78c4b519fa2f4aa77cbd31e7f11445e7475b8c861d6c001800f1e7d39be7378bbca9d32f6411684d5088a17742fd94e8a9db02b41108bbd0aa24b2c0bd81a329d739d45b754e98d5e2f4a746cbbd03123a32a73c6ad179153962618bdb1eb23c72a71c6a90d562f4c5e4832f10cd538632383f1098610e2a6fc095041d537629688ef029924f649c893d0ade250aa6dc36b1b4a4e76027814498c31ccc375939c974315cc2ba8af28a9315242a7827a970f2e1c5d0818718c12e1e0cd8b869c67037471949b9a2920b4a4abc9b912ad25de4bb8978a9b34e9c7eb54d782de5356384855aa9a725144da811d14294efe2d393bea9a316cc2524c4d85820f9223fc47f189a12045e9447f890611fc5e854cf874a0b62a66c18102b5532e1148172a993085429d815aa98f014c21554c58092052aa37c04d0dc61b94a3754c380a2052aa37c3f928dd3ace37186e5003e3aca3adc3270eb553066ae94bf8ea601c2a5ec1c922ed31fe00a843091cb239463f54bb8a36349435d8730a1f30f24a174c1b822a07325bdcc1b21f22deaa5cc4ff24b952de13183e4a96b01fca53549f883a527a5cdc41d173552ce163845ca963137c2f9451d89ea159428e54af88424b52a56c42125313f167e28daaa9570b0c22d54a98da21b5432e54a785760b42673d08910f932fe65f864519cd460e3689182a94b2f0c3148bcca94717742d0859ca9431c1c15d86630daa0e42a4fc6910c695276093816103595146015850d1ef651442cb4305860a0cbc1de823101a1526e01781cb254111a623485c90b2d526630a802b05c60d947ce8f01077a134c0e5847aa92f0b8c0ef9495862203b405254938e521c8430554918d2e474aa47c46b0949523639083eca9170cf4341548989a63bdaa43c9ad09be262a894d129150152168cc864b050a0a9416454838b6e21d2a3fc46b0d0151f626b8eb49a6734cc8cc547187ba0e42a30c6e30dce517e337866d153544a62068a74969711042ae48db81c2037c5a8464d84d60ab212dc4d109b21a0201ad129006a193446d85190dc61b1437086e70d92096c5458a9d28e22a7c30786f30d3218ac4178d25103e47245a5864884b71b9c37091470e4215cc449896112ca096c12e834907d9096ea3e948104b6430285dc25d0c092d561718fca969710b42db85568c9b00d432688db16961b9437390bb0e421b848a3896516aa0fa41f6832f28f92d56390825504ca43045aa834907cd2d5612a826521821b1c3938b55066a1a0a860c7290e4251fc0684b558e521c8478e833d21812d2e37086e70ae604744e948db806a1b94373819312bd193637286e728c2236c2b98a76806b046c03f81b10c9a098ca2f807f023619340d881ad045200d437186e50dce116c22e82cf05a20d241a58e87177500d608d807f036206b4114817b22521b8c3738b2b006a01c43a68deb29060b3c1688b4b06920d2c1ee8b55064a0dd4154886704d228dc22f5483823601fc0d882630c9a517ea2f807f0362097c0d682290e4251b474980d106720f9aa2fc6e50dce517c46d856f14ed51e67528070a8df125c215546b8c1e414246dc6e10dce2a2a326c64d11b5518e26b8556a25351ac37186e10dce44a4a38946f28f2518aa40c6c50d9208b4114855aa8ff1734860547d8c9a1ca439086050c16173c694546f8dc651bc2b9866f0cda26baa3dcaf50aea264aa3cc669153951de2b78573135551d63348afca8e705c401482bea8e3193437186c70d8a1b9436484450cba198c2ae855705760cec11b84d902e2007401580d100fa117422d8e87085544a6a3586c70d8a44a4a3884450572198aa38d4710e26518aa38c7130cd21b8c37086e7153944a63899128a8df1b8c372866d0cde2be2a36c6c50d9211042ab84cb08b944a637186e10dce2a74894946c8c9b1b14364864ca8db19a4a31512980fe51ac36386c50d9244a422292d70aba155c0b287211ee63abc1f6546b8dc21b9c3898a8aa8d301fca33c257036151962b9899aa8c71b843738a9ea8c31b9c4b0545f8dce) (ReplayFast.packedGroup 6 0x2f227b0c0b9015e0c5403283f51ec218fc68f82bf22922f1c0148bc3062e00dc5e4806f0e9a1f74218853521722ef429f8e6b1e3a2f5a85cc23502f13d8605790b91ec22f2285cc3f5017210cc3f38757015e2cbc18b8f791cea2f1c01882791a3e195c3288187177a3a549e6920e9eef02bc18a80fb1d26219c26684c7179e2f6c5e88641058a2dbc7b0c2c129fa2f0a7a6c6451eed332607b8eb4970b541401b90e70e9a1f7426984d917a22f5c8998cc88fbf0b14a7347d98c822f623cbc6af17b10e7e5e8826d87ea10ca0adc2c507c9006600c8bd4807f0ddc5de4019885e0b0c5e1953f179a00fc0ad8bcf07e21e5c5ec90b917a60b1402f9535179601841cf8bbd0452068c0b88f6102ee03fc0898bbf0a6a020c5c28bd70aae341c38287df1a3e00641368bc6873f0ddc1cf4797aa7e10bc15b815b179e2f6485c8bd3058a2f240308797177a08a4a9c4797885e0b0c5e18bcd02b62f3c5ec806121722f4ca9a8bcb06e22f541cfc2210a7654b41cf877517921f9c1968d071ee62f5a0adc42f02b60b145e4415b81e22f64217815b2a6e0ceca3e415b885e54d45e58bd9177a1e5c5eb84d517aa056c1bb87d882b710bc03080f1045a034419d8bdb1d262f245ea953517961eec3b5822d04420ddc0c586ad02b62f4c29a950c8f2f10bca9a8bcb177a1e5c44fc72f17b51e5e3cb87730f8610bca9a8bcb17b20ddc5ea87d9831637da3cbc42f2a6a2f2c07880610676135c06882271ff20ddc7a6442f97aa1f645e28bd901e20184a9f8bcd085e2f4c266952b179e0fc43cb8bc7215e0cdc5e58f731d6a2f5c5de84c106fa227a3cbcbc517b254ac5e786450fb210bc5e9953f179a03c4030944501960cf41988bcb179254eca9e8e1d177a1e743f391750a6a05dc96583710f2e2efaa9ec37d1ba61e743f3853b22e954ae217953ca88b0b542669445283d10be3ec8bc517b203c4030842f179e135ca95954101a2511675a822b044e5112aa0c7d917b20cc4a8047d98fb254fe5ea8bd908a6113c5e9842f179d1f665ed8bd9178a190c3558bc9058e2f0ca5290dd0f3a1f645ea86718e2619c2a9ec45117a554ee137831917b205ec0d18bbd06f20aa43cc87c11bed54d619c822b01e201841628bc917b254d40688bcf2a6e133485c8bd2aa73507ca9bc6ab17b554d603080f104560ce406884c917a6135ca82553389621a7c5ed9531867654be32c86a6aa5b14ec0c5815aaa57135c0788061215e0cdc5e580d11d6a0c941168227177a2f5c1be8ff91e9a1dcc6ec82af0c7e1a9a7a6cf4d17a93b763228643179e3b745ed4d198442016c1be800f1c3238c471b80130561003e006800f1a31447e18a832d065e2f145e5826f06fa432e1588771219539f65de838717950b5e5ec80c3017e030416b8b6f01ea3aaca808bd285af034c01b806f0e9a1e7c73e82d7179139f607d8bd31cfa12d425c8bcf0cb22f6a73ec0f7178203ec5e980d3018602fc01b863f010a2cbc88f8bcf1eea439c29a87530f2254ac05a832106462f2c5ed86510cae54b45de81810a7e2f5c73e85dcaa5b0e1c0bc93b782224edaa95c05910ee1f6c5de8213042e2efc5e583871fd9447e07d8bd3006e439c31f874d1bd6447c5e286592a532f6ca93c6a917b1447e136831f055539ae06980f316de03ec5e980f7178206045ea8e6b0bd21d4c3c8911eaa4b05ec0c081711779548e18b82ed03c953c629a853f29e1547e19c8b2f00520454a8f86d927661c1415f551f81fe00a40a785350672019432882bf06e2547c0ac87751aba1f9c3a99521179e19e46648bd0aa4308c426b80d129d701f406994eaaa3f2ef4a8ec18b17a9546e3ee876b2a360dc41c38bbd030e056aa8dcd2b1a3e2f3ca8cc63f086d545e0698bd3200e03d45e0951596de2f540cb8e74aa2708e433e94a30bbd544675d8bc4aa1f005400b81570ee20aaaa74c7e30fca35746ec815700260aaa755c0611d5544ce29b8bd49dd7085c18d87da9d4b10cc7528e749d3f19f45e3407b810a0c8470c407782c6018c0bd8371096201dc5b7807b1d3e2f3c261913317b62f1419d80d09d3f018c0b3807700f62dbc05884b102c605ec1b88e9f23723bc45e88bcd097e378c0688bdb0e9a0cec19b8deb178a374c5e34e9f80c6059c03b81b129d22f4c5b780b102c605ec1b88eeb17b612fc74f8bd09dd718fc5c58659178e2f1477590c4a9d312d425984b709722f3c5e88bd717b646e48ac94e917913a7e034837102f6059c74f8bd70962058c0d8950d8bf6177274fc0b1017213142608bdb179e46e4228863f0cb211345b78bc5179a378c6ef82ae9bd30c6418f8bc91d3e2f1a03bc1a300ee2f4c6f48bcb08a22f3c26193b598fe0cf45ed407782ce018c25a84b309722f3c5e88bdb07fe46e4a8687070cb201dc9da407b82ce543c03d81b0aa1f401c07b84b5096612dc5e48bcf17a22f5ca7491b89bd337a407a81b09bd337a40d85133816202e425884c317b6034419b8bc704de3bac1544de99782057c0b1806302f60dc405b84b108a22f3c25d84c109862f445eb8bdb01a20cec19b8331178a2f1c5e4826f1bd21e5c0eb9133177d543625b84b917ae2f6c03d8f1c9feb3a0c7fa550b80ca2cbc7358e09178600c41388039005e3a0c5e6550983362f52a83c23702e5540e21994ff8c8a2f62a7ec0371ef1))))) (q (q (q (ReplayFast.packedGroup 6 0xdf415880131bfa11fe0c28bd481670fc45e980e5020a2f1404180b3177e08bc1188233177a2f2c5eb950d1a31118e73a874d0ed63962217c3f117a603940828bc5042210bc114822b16de2ef48e38bca81cb038407282d6854f18fc2a48bcf07e22f4c0828bc5054e2dbc00c8bc1089e2f645e68bd50c8617a45ed879f0a922f3c1f88bd3020a2f1402e821108c646e429a847f01761f6c40e87f709c211f42af857d0ba617145eb447f820a3cf45e2446387e22f4c5e8847f07e613843fc87e908c50a9e3e98105178a0c941538bcb19825544aa147d397aa552c61880031dd51e7e042808722c22f1a3add4ff0e8915261f88bd3096a15245de822f177e020c1088105178a01741148bc101ca08d45e583251c32385411b8bd7019a032c5ea8537086e40ac31f86a717b515265ea83f117a612d40828bc50a7615245e0842f044e08ac5b78bbf17960384438454987e22f4c10880e50bd206147518185020a2f14a6488410f3d0fc63ad8bd90a922dbc0828bc507e22ef411a8bcb0fa62de21f8c54916de1d6c1f88bc917b204145e28379058e2f0c13587d305591d6e3ce87e717b215245b78105178a11442298bd5179e2f3432291750a6e14ec3ad8bd687e32f642a48b6f00322f040828bc504220c64071845108a62f545e78bcd0c8a0fc4846882b09821e745eb87e7046e10d429d8bbc8fa7191479f475b846e2ef22a4cbd9020a2f142a480dd178208a4113822b177a2efc5e5837d2a9637c43e98d5d000e52fa2a4c549020a2f14108875b179e1914846832517963304aa888408eb7552c3ad4cc1845608d45e0818117791d6e3ad8bd1010e15245ea8c31820a2f146188bd71cea1d343a8876b204e2f2c11a8231177a2efc29c8ff919811d6e0828bc50a9208442268bcd00721d6c5ed8eeb1e7b0c7c74f4eebaa9604145e2805d042237d40418bbf045e08c4775475b864e1d6a2a4cf3d17b602c46188bd709822f3c2a4874d2a9639d2618c105178a084411b8239045a2ef46188bca9e7b02c405c8105178a08442628bd7046e08e4775ce8d179520ae05c8105178a191426082af17ae08dc11c8bbd0f3f0df45e545499bd61dac05c8105178a152431f8e1d05560abc5e380130f3e2ef41be8bcb045608e45e0953517ad1e7e11b8bd7097a45822a4c76b0f3e02c40828bc5042220ac5e5854917ae08dc1168bbd186345f45e0482b845608d4118823917822ef47fc8bd710c212f429a91b917a1152605880b9020a2f1410884bd17a23a341178bbf0cfa2f1c13794ce820b04142a48bc1003208a43d9c18916dd1526082823d0a922dbc1628183177a1eb611a83e48a930654082c2110f5a1dac2a48bc9058a2dbc082953b1e7a2f2c5eb87530f221ecc5e080dd294a09323d9c229007e37c22a4c5490ce3038c06f82d7978200645b741058f5a1dac8a88211046a08c44208bbd1ff22f3c082815717b60b5c80145498f5a1dac8a882111dd61ec43d9875110561e4479e8b6f00320b0c5e08bd9178609346188bcf0a920bb45e386711a3d30c600c8bc110822f2c6188bd7294b17945ea4c31846e08cc5de8ff90c11152600c833f22a22cbc2a4865917b604145de8235046e55022a4c2c3019a032c15f8d1f005a0c2c225845100fe113c2a48fd11862252a775c33f22a23baca528bcf05a6555e1389555a006554ea9b8bd8a94b3bac5b78f3d0ea201643d6876b22a20844065884117960c6ca5291490c7e54ec5eb84c11c32004475254a5867e0b4a896c89f17ad3bae3d6876b22a200641618bc117b22f0c3558bdb2aa62f1c6958bcf00be21045e5867d17a2021c25d8eea9083084411a823104722ef47fc912d17ad1eb68a8874d0f5a210479e8b6f00320b141618bc117922f0ca528d1f178e554e18b82ed1d8152965ec82c517920b0c338c63f0d5e2f4c2298bd5294a19c279ec07317920b0479e8bc2a2a355545b7915105822f2406f8f0f22a20b041b8876b1be250f28a8d55516de2f0c01b80710e9a55545e18bd916de00dc1b8876b1be22f048a887530f82554a6f8c229044e2ef46f88bbeaa8708ac11a82311782550c5de555580320b14a1e47c39be21dcc3e195539bee2f52aa8cd5d0ea639d2aa7c037178554ee11b8239045a2ef4a9d8bc0aa9b08a40cc8bc0aa9706545e08229031154ae29f8436820b04141158bc12a560604aa38b6e820b551c08255498e9a1dac304410596de061c5b78bcb065254ec5e08227045a2efc5eb84c52a9200dc5e182c1020a037c5e45549844e3fe4a608608aa5754acaa3c2c52a7351f45ec552b84722f5c2628231177e2dbc06e95392a5555161bb8bcaaa772f2c1bb8b6f01ba0844a9d8bc3006e3a047048bbf0e9a08cc3b58bd72a1a5332aa1ce35177d07965b78bcb06360374a9d8bc3006e07941768bc71a56347c5e7863f0cfa3de45e85541979654fe3978bd6aa7b11345e6553b847a3132082c105010608441bb8dfcaa73033405f80c516de02bc1918329063a2f1c5e58bc9215e08d4118823917822ef47fc8bd703020b045e180371c121d343b59535aa1a2182a96c6a917a554ae814950d8a722f52a82c06701a20cbca3ec6ab179151e63209479086d44962c7900c85af09e45e3827117860094a3e865905ae44945e7547d8a6a00b49078bcf288b14ec5ea520f89ae112a735c3171cd6) (ReplayFast.packedGroup 6 0x2f3c323837505633c2415847c38222043c26284c3097e2f5c5e78bd11ade46e22bccbdb054e2f1402e810f0046004c2bc86cd0e0a1c1c0bb87c30962131425c8bd717a634a42ee47c397b62efc10e83c701060c84015801d004600a405d87910e5e2f5c3e184d120161a2434792a105d11f0e0bd821d0046004c06885dd0bc209841268bc08af3044c0888b2f0c361b621c6c7630fae3b32153c2a7070e2f2c0118013071a034c07280d117a61334265912c871b15e45e7805f021e2efc1538387179608740888113165e0e3436c837101060c843e18bdb0ff22f4c25a87630fae3b3433d8bc68ff3043c5df82a706e20e1c5e58579179e1f0c5ed80230026507c26680d101f6511a3e1c05f043a020c19080230052004c26187630fae1ed43298bd30ef6034480380fb17822f247608f7105d63b341d182e9178d1dee5e984cb2a7d194e26187df16de1f643a14579854e0e1c5e5811102262cbc1c686d902da00ac329920f08962f6c26a953e854f044c0888029165e0afc1538bcf0647194c32d86d8854f2cbc089811100520afc3288bdb0c7e043c5df8321085a0c8c3bd82a7043e2f5c26884cb17a22f4c2bc94e68ef7130c0728bd3098e132c5e88bd707ea15fc74e8432854f2cbc32882a716de2f6c261863f01061d0a153cbdb085a0a9ca9c4323965e044c0888029057e19445ed8023002603441918b6f0fbe03d45e943238046004c06880d3165e044c0888029057e19445ed84c30c7e043c5df808306421d0c011801301a2087c1098bd71782401c80c94e6864300a459783150ef60c8c5ed87c3057e0c845de811102261942190c3150046004c1918bdb00521dec3e182bf0d4603441908bcf016a03fc3fc807d16de061c6f1d44502ad30c6a22815c8ff30c54014877b0f860afc31f8321179e02e43ba87e7288a10da3fbcbd3200e03d45e08b6f030239d23e1c36106e20c8c5ed877b016a02bc07f8b2f0fee2f2418b831b178e2f2c33d838707121b645de8117177e1fe45b7801917822f640c187c28ff3061c3fc47f780260b041628bc316de2f6403d8f7717a50c8e1908bcf0ef602e4057831500521a5c194831d17962f241918bd107ea15e41c38bbd058a2dbc5ec81870c823a922bccbcf057e0b0431f82a7178653f45b74323863a2f241918bc706522f2c34b8321179e1dec18a8029002615e415f82c1054e2f0c5b78bd921d23ddc723940f17a60d3c5c28f348af30c8c5e3867f063a2f241948bcb0ef602bc597837106c20e1c1c486d9177a045c5df82c1058a2f0c5b78037030e3a02190c77b165e0c845e8877f0af22f6a3bfc02b0052400c32c867906c21fda2bcc3150046004c1908bd1099e034418e834f17910c863bd80b5015e03fc3bf837106c20c845e583870af22ef46188bdb06460c745e38bc9202a2f0c1628b6f030e36f601b8cc19d0a0552618cbbd00561964907850b2a3e0462190c3610ef600ac597832906422f6c5e386590cf61fde9d9920e8af30e8c3bf83710ef602d407f8387177a1fdc5b780191782060c0aa876d0ef215e426b84d517b62f5c19190cd178e0ecc5df4579862a008c00985788fef1dfc3bd8387177a0dc405a831501fe008c009818702aa35743a987f717a61324a8b80d08fef02d43bf877b070e2ef41b880ff030e05546ae87531fc20e241b08461062a00ac01187f717b6196490795211ade142c2ad47f7803a00a434b832307562f1c17187f70546553a3bfc77b0052004c8018bdb17b20ca4a718bca8ca31944a01477b978a0c7c5e38325179633041d9802b0046007494e8c31064e2f6c0148013165e19ec3bd8bd70efe142c8e1855302311dfea89850f0bbd1dee5e2831f178e0c9c5ed867d17a20c945e58cc107662efc1d183191792004c18a8c311d562dbc011901d178202e407f857f219a1dec3bf87510fd61194004842f17a933065e283191792004c18a8c31064a2f2c01180d1063e2f1c014834d1afd30c60118bc510822f4c18f8bc706322f241928bcb064e2f6c057831501fe004c59784d917ae30c41ed83dd06e20d845e0867b0bce4ee41c59441177930c61938bdb09a62f4426b8bcf07ea13645eb831f178e0c945e580b901fe0e8c1d98bbf219a1dec70a950290830c9c5ed8013099a37a2415c6472195204625c84c317a6219c5e747f9aaa2055203dc01317b220ac1a78e92802b08843a8805b01ca01ec5e3874d0fba004c00680150fb60c9418d8bc517920b145b787f90582347c5e18bd910560dc4749881101ee2f02415c4d7170a2f3a408c7530f8206041cd47f98c7e19644288bce8fef039470447d3806e17a61608bc28af301f4068457789ae004c2a4c3311d5513861988e3e885f03740cb8e0887e31e746f587e70e9a10cc0048070854f0b14330424b97b22e145e1418584423aea082cdd9218902ce6f18bcc80272f540828bc507e22f4c00984b717ae08e45e58237177a0df41168bc104663fe407285e9030a50ca009c3f117a603940828bc504220a9c2178bc10166004c5e58235046208e45de8bbf1ff22f5c2f3818317aa14e4125875f02ae07741938775102215e42bb824f0dd636f2009c3f117a6039415380b3085e2f040828bc500ba084419280bb0f22004c5de823717ae179c126954d17a9004e0828bc500ba0fc45e980e5016608441928e191c6e)) (q (ReplayFast.packedGroup 6 0x3abc15f84c717b62f5c1b88bd117b219046af477d836605643be80df177a1dfc1998339178e2f2c1bb838c8eff020c06f8bbd04360c840d981590efa02cc5e780ff00520afc1b894451c611df60598bcf01be008c01480130962130c2608bdb17ae0cec15f80d106c2046428782d78a164d82109c0df177a086c041832101fe37f43b7818305ad05660d980df016605643bf8bd30366084c19c877d01be2ef410d80b3179e03fc0118013099a507c0688bc10fee03d43a68b6f0ed606046f1477f896606cc10983390efa037c5de821b010602cc5e783210efe2f4c1608653058a2f0c5ed807b16dd1dfe0d980b301be008c00980fb09c205623bec0b301be1d840ac438d81be2ef4041821b0642016c1c64213979606cc0598bcf01be2ef4011801302b20cec3b08213096212d40688bd3200e1fdc07d80f517821d345e48b6f0ed638d40c0837103c9084e06f80b30366056419d8761177a086c0418bcf00b60c8407f80bb1aba00fc6184159a81e52a432e86d3023102ce0ac80b3007e2f2a059c0b304262f145ec865917b6004ca71467989922f4a2bcc0df06f22ef2153c32f066a2f245e386712241084e06f8bbd06f205620abc0df177a008c00986788167037c5de80ff0056084c22585350af22f4c2288b6f03120a9c05b80b102ae378405942a78056084c2bc8bd308a22dbc2268bcd0072037c0c4844b0a6a2ef407f82a717ae088ca608156854f15e45e9821302b2037c5de802300260a9c5e486799e3e03ec5e58e9306fa2f12153c2130af22f4c2288b6f17b2037c5de8023002619c4153821504422f045e590071e3a54145ed45798426037c5de80230af208541108bc11796407425945798056084c22580df0af22dbc0c480e50a6a2ef407f955102ad15e65ec86a917b615dc259c79717910a9e0158213089614d406f8bbd064203fc15381570af21d7a153c0df0311084e0ac837101be2ef401480cf057e0de45e2415982b2132426b8e0482b3037c0ac8d5d0ea619e45b78213178a0a9c5e481890ce239d2059c44d01650a9e0098b2f054e0cb4433881109662f4a109c67916de05646ae87530ee63764190847f04262f2405882a68cf311445e9879717920a9c2bb923e84270c8410940b3831202ca109c21300dd11fe7b68213800e0aa20acc0df177a00ac0098b2f08fe2f2c33c80b7042a086c5e08bbf0032045408b8b6f02b2112c3be864f200e084c5ed415981be2ef407f8535031205623bec2a7179200ac597844b0c9e1ab45ed467981be2ef407f951d02a911fe06f8bbd01fe08840aa87b3003211fc5e042a781be2ef402d832101fe00ac33c8331065a0cbc1958bdb178a2f2c5e38221010a0a9c70c80e517a62f6432190c51bb211443b98b6f03123d5a3b8c771218919e606f8bbd064203fc011801301a23aac06980f716de2f040c0821502aa37f42bccd5d00062332259c4b317b61dfc5e8403f81be00fa153ce031c6e057477790c4843f1df43eb8f4481bf037c10f8bdb06762f1419e8bcb066e2f1c79380df043e2f6c19d8bc5021e2efc19e8bcb066e2f1c1d2826f06423a7210fc0df29e62f24197832b065a2f2c5e38bc5043e1e54153863f06ea4312153c21f0f2a037ca798bc9065a2f141978bcb06562f1c1538bcf06ea21ba153c0df29e62f24087832f17960444067802b089635bca9f421f821e2efc06f94f317920cbc5e5832b178e0e941968bc504de0c847424213aa0a2f6206fc01301be2f3c10f8bdb0af22f2ca718bd881bf087c5ed80230026037c06880d3054e2f140878bbf0642191c26186791782084c846467981a6091600c880d16dd087e06f86a7165e004c0878111022615e45e5821f17a218fc3278245179d087e33c867d043e1b62122c0230026037c06880d3054e2f140878bbf064212ec8468213178200643a28b6e843f0e2c8a940df843e15e45e582a7021e044c072876117a6132c263859f048a2dbc06f80dd179209b61ee8bc0848b2efc0728bd3098e2f442658bd70afe13245ed8019040e198400c8bc1178a03945e984c9179e191c500824509ce2c4a10fc4b1054e2f140878bbf064209b410f821317ae2f0426c84d500322f6c5e7918f16dd09b625882a7178a01740878bbf01060c843b18e190eca376470a87eb0ff22f6c13684cf179e191c86d84b1086509b60878bbf01060c8425882a7178a01743b287eb0ff22f445ed84b101060c8402e87650fd638643a88e151be215fc5eb84d5179e191c1364df1896211941fa83f3179e2f342278b6f10e7542473a47f98962135c26c84d3179e2f5c4398bd08af30a9c5e2805d021e2efc0418321043a15e43b087f90962135c26c84d30eca2f3c5eb8bd10fd621ce2bf88728ff315e43b0810f177e08741538bc50106044c088832100262cbc3fc863f0c9e2f3c74f8bc71be219f45eb8bd1098215fca7c4e9f864209bc1d28e1d1d3b1e54742ce2105b137c633d867d0db21c14a5185530bbd1fe635385788f871544907477b8d4e18fc70e8e9e8ec3008c00980d301ca03442668bd28af3008c0098bdb0af2034c072877b01a115e65ed810f177e08741538bc500ba020c19085790f861d8c70c8dd91c2a1fe429a8de9179e191c21c80170ec137a62a8953e8ff354fc1538bc500ba043c5df8083064208743e18e191c2a1d8c6ec802b1e6e) (q (ReplayFast.packedGroup 6 0x1ed40db8ecd07462f1c708810281672dbc0c081e480db12c48a78bd1097654bc5e7403f97822dbc02d8bc509620044036803f229e2f4425d8bcf0cb23bda01fc0130962177429a8011030202c40078ff9177e00fc1d1886107b635741c083890ea6542a036c0131a51016e05880b701723aea01fc0b7096217748b885350afa399c430401186760cf45e291271795003e01580b3179e05645df800f0962130425d84b517ae2f445e9859308f613a48a7400f80b6003c5eb810517b61e7c008806d01be2ef419080ff007e2f0410a82b0807f02cc5e7803f178a008c0828bdb001e2f5c8ac8bc900322dbca7f8ef8820b016c0078bd701662f3c01f8bc50c8e004403680df177a0c841098215048a2f0202dc06d007e2f140598bcf01be2ef4190805b020a045c5ed86471a322f2c197833517922f1c3568e1d17a61e743f3902d29c22f442ec8bcc820b033c036803f178a003c5eb80b3179e037c5de80ff015a03943388bd31792055c198832b02ba2f6c5e387730c8e041208bc06d007e2f1406f8bbd064203fc19e833717962f1c110837d1d4d016e036803f178a003c5eb8159177e037c5de832101fe164c5e8808700b6045c5ed833d17960884744411782b22efc0078bd70b262f442be806d007e2f140598bcf0c8e40c202dc0cf00da003c5eb80df177a03fc05680e50ce22f4c5e4815702ba1db43f4821e807f003c5eb803f06662f1c0428321065a2f2433880df177a016c19c8bcb04421d943f5821f019e03fc009811717820ac429a85de843f05645df80b3179e15f42c9919b17a1045e06f8bbd01662f3ca22801916de00fc1968bc90ce2037c5de8339179608841998bc7010a0c8407f81890ebd00fe0078bd702b22efc08b811501be2ef419080ff004600a40098b2f002201b401f8bdb0ca21e7c26c82bf01a20dc4718821504422f045e5951f04ca177201fc06d007e003c5eb801101662f3c06f8bbd0fbe2dbc73f8bc10fbe2dbc0598bcf0046539c160824b203101b60598bcf01be51145de403f801e2f5c00880b3179e037c5de802300262f4c7b984cb1782034410a80f516de0604a2280b3179e0c8403640118046004c06980e501a2132c5e9400f82b22efc08b811501662f3c06f8bbd00522cbc29f800f178a00fc19c801106e20afc3288bdb043e19c45e482c1058a2f0c5ec8b6f006e061ca3c421f82b22efc01f801106e200a40078bc506720afc5978117022a19447238bc7010a2f6c31f80df177a088c0598bcf0a7e016c19080ff00461d7c3b286530fce2f4c4358bd103063a845e04011801e2f1401f833901be2ef411180b3179e14fc0ac8bbf022e045419080ff00522cbc64f87750fce087c7188085010e00445e38bd1087218fc15f867f07121b6210fc0b3179e1d84153403f801e2f140598bcf0046004c5e5803f043e034c072867117a62f24270832d054f2f6c3ec877c843f2f2c0598bcf01fe037c5de803f044614fc1908e310f3e227a007c579043e2f240598bcf054e2f6c32382d701be2ef4111853f064203fc3be800f1c610b5e0598bcf01be2ef407f832b065e2f1c5e5837d0ee2327a153c21f1792037c5de822301662f3c29f832101fe0cc43b0879f1c620a9c1be94fb17810a9e10f8bc906621d8406f8bbd044602cc5e7853f064203fc158421f81be2ef411180b3179e14fc19080ff0ce2087c5b7801917820a9c5ed879f0563060c3af42a78ce2037c5de822301662f3c29f83210c8e084a10fc67101be2ef419082231d75084e7c08f99087105660598bcf01be2ef402d83210106086c1538bc9071a19c431f81590e8e2f5a0acc2b117960a9c011838d02b2037c0d9940f01662f3c10994e50cc5084e1588bcb054e2f2410f8023002619c421880d101be2ef410d80830366016c19080ff005600743ae877904260dc41ed83a3253a06dc08c857d05ad084e1538bc90ce2084a158c2a7179205645e280df177a0df415842a7854e2f6c0ac8bc501be2ef410d832100260cc43b084311d563aec5b74431854e2f6c06f8bbd0436020c0598bcf00b60c8425884d309b21d945e88bd70fce0fd429f8430871b037c5de8159178a0de45e4821f02b22f140598bcf01be2ef4011801305622f2c1c684b1096a31fc068900716de21645e0438d97920ac45e58671054e2f6c06f8bbd0436020c0598bcf064203fc718853f1e0e2f5a158c21f0ce20a9c5ed8159178a037c5de821b010602cc5e7805b0642008c00982b10eba21c41c687e90a6a14fc5e38bd70ff2034433e8bd107ea11942be9360856302cc5e780df177a008c00984b1096a03445e980f5200e2dbc8938bc0843f19c41538bdb02b22f1406f81b3281e2ef410d80b3179e03fc00980cf067a0cdc5e58bc706fa0e9410f838d036e13042be8bd722f6177a153c159178a037c5de821b01662f3c190864709861d8c3bf8bc90ce20ac41be82a717951dfe3b180b3179e05645e2864701be2ef41958bc7288a447a3b1c0b3179e05645e2864701be2ef43b183790ef91d8e06f8bbd02b22f141bc82b181662f3c26180df177a086c190808300b61d943f387631bb205645e2864705611df60598bcf01be2ef407f80230026034c07280d117a6132c2638bd71abe2f420acc0b3179e037c5de80ff004600a400981590efa034c072867117a62f241968e9309c2) (ReplayFast.packedGroup 6 0x2ef45e2805d22fe001c00c8b6f00ba01940318bbd071e061c48988a280bb001c033806500c6460c91c800700ba019400c8b6f178a018c5de818706f2244c44b405d80322dbc0328bc500c602b45de8bcb064a0612003c05d17b600645b78013000e01c45e2866100de3a6c0688bc7020a0cbc70e8bcb1bd61d340584071800e01745ed801916de003c0098e930962110c5e780b317a6131c2658f7717a22f5c1fa8fef0fce1d5c05782c1178600dc08b8071015a05ec0b840af80322dbc04382230e8602bc05640b381ca045c2f4400780322dbc00980df178a092c19682c11786001c08b8bcf10ce0a9c5e9400780322dbc00980ad000e05eca39838701662f2a08bc01916de00dc7bc8bd1098e03ce5c28bd281bf01745ed801916de004c193806f1d3603445e38105065e38745e58deb0e9a037c5e784c30e89037e00c8b6f016339d40bd8117031101be193801916de004c06784b100de1d145e788672a5901be00c8b6f001e004c05680df000e1f940bd8dd91e0a05c202ec01916de004c01f833117a603442698bd109ae2f3c70787e70eae1f946ec8e15010e13645eb84b101ca01745e2806f00321f4c5b7405d80322dbc0078013204e3d3473a8bcb06e254941364019803203945e9845105622f24009805d06923aaa02ecbcf05622f241638bc3058a2f140098bd900c200640728bd3007e2f6c32190dd0f3a1f9c05884c7073d00661588bc9058e2f0c1628bc504d603cc5ec8019178201840078013059a3aac258805d016a21041938325063e2f4c5ed8bcb178e15dc15784d91dba2f3c5e88bd707ea179c21987e30fca20746ec82ad06e253c42e2857f1c8e2efa02ecbd900260ac45e482cd1d5612c41628bc500322f0402e8bdb0aee13645e78bd70c8a0864846405d97b2004c1588bc9059a3aac25882c5178a01741638bc300322f0432190dd1c6e0b5c70c821917ae132ca938bd285af2f645e286430d2e021c0f58bd1099e1982166c2b117920b145e28bd900322f0418a8331065e0cac5ed8bcb178e190c10b91210972130ca7742b18f2e2f4c22882b0848b09140e642b18f2e2f4c5e782b101ea2f6403080130c8a19045e28bdb067638fa158cbcf05622ef43cb8bd3059a03d4030800f002612c426180d117b60cec19b8bc5178e01fc2298e1d02e62f343ce85350fce45d2166c01917820b345e58217063603d43388bd900c2004c3558bdb099a034419d908d17890b3607a8bd91d9654da158c33f00320f9400c8bc1042a1e5c5e980f50ce22f64030801329ea0ac45e288410c8a0de4a7993b51a890ac6009806101ea0ce406884cd2a8e2f6a126c67104990abe26985488447088c1128e7c854f092c26b952884df13545ec95010497004c03d8e92848b0e8c7b8407b85822f0c07d8bd300f654a210fd523178d055e0ab87530f8201a4060819b13720dc46fb415781a6055a0f2c00f002614d429d8bbd070e05e20dbc3190ce2003c00987511c6e39d423f817b03120dc40b8415d977a08847464159978e40845df4157833639d207fce6f16dd02be1c3872f1795001e03180690ce22f240728bd3016202bc0698013020a13844338eaf01be2f6c5e78bd70fca19046ec913328f2001c01b82ab17860b045e240ad8ce22f240728bd3002601a40828867179e02c40578bbd031202b429f8bd71d5e01945e2864506f20fc415740ad83122ef43388bc901ca2f4c0098069020a219c5e780b1015a02bc07f8bd71d5e01945e286452a1e53a421940ff83122ef43388bc901ca2f4c0098069020a219c5e780b101fe037ca9580650c8a2f1207fc7e30fce35743ab80ff225d04165b78671179202c4007801306620cb41958bdb178a2f1c3218e1d0f3a1f9c0828bcf20560fc429a817b02e60622082cb6f0ce22f241968bc506622f6c321832b178e38746f5874d065e2f2c0728bd3020a045c0bd8071007254f208bc00f002637a40b94105977a19c45e4832d178a0cc45ed864306562f1c70e8deb0e9a1e646ae832f1796061c30480ff800a01c2059c0b3178a19c45e480e517a6034c009806309c22f6c3218b790f3a1f9c1a480df8026034c0728bd30ce22f242708bdb10ce03445e784c71fde0fd45e840b38ce22f240728bd301a6004c032832d09c23abc896406d8d1e0c4a02dc0670026016c5ed803f05a1016e02d8bd100ce2f14420844d179a1324009806d10ce0b42036cbd9178a190c1f98b6f0072004c0609505179601b45e3832b05a101b6009826f1c3a1e546f58e210fd21d3416c919d00e20e8c1d2857d031237445df405b978a016c5ed806d29e60d245e4406d97b2004c433947c80b70ffc033844d179a2dbc2648013007e2f247b7874d1bd61dec5b7844d179a004c033803f17923dbc3a68deb0ea219c419e833717962f1c0428e1d1ba618fc1be8bbd0f862f5c8138b6f016211345e6803900de1d4c3e08067002613145ed803f00b60b440098bd900ce2f5419d86592292507c1b88bc1033237da02dc067007e1324a9882cc807f03ec270401196de02c405b80b9007e004c00883311d5d00fe032951080232f045b78bc9030202c405b805b178a00fc5e580b306e200442f09433049a2f54002878f0ea210ba008c37117822dbc00880b70962004c59785dd0bb601b429a87090afa141c7fc8bbf299a1db43b987790fae)))) (q (q (ReplayFast.packedGroup 6 0x645b780fb17a6003600695108023000c1b88011178a02dc00b8bbd000e034c00c8b6f03121e6a008c0052a662f3a006c005179e00645b784b70159001600b8bbd000e006425a84c309822f4c8038bdb00222f5a001c017177a00645b78187002e2ef400280f3000e401c001805d178a01bc00684b2800b000c02e8bc500de00345e48017177a001c069801916de01646fa8031000a00e401b8dfd179a2f0c1b8807680df001c0078013165e02140438083178e2f445df8279076640847f581d50d1e163473b94de80bb00645b78017177a061c0018017177a001c069801916de0164596805d179201bc3a687530eaa01c43c887b517820d0c10a8e330fb60f0c04181f080e337ac3b58017177a001c00782591aa639640ac406fa9d6001a02ec017177a001c069801916de03dc5e082151d75003600b8bbd000e03dc5e0821501a600645b780591b99000e00b8bbd000e034c00c8b6f179608840018bc901ee2f040c0800d0cca2f12006c017177a00645b7800700062f2407b8bc103022f2c06982c1178600dc43b8e09001a5522001c00701a600645b78059002e2ef45e582210006386471b87db0e9a01745e2837d08fd01760378017177a2f2c110801916de016400380d300061f6c3a6805d179a01c40188037178601de1388007018202f400c8b6f001e0afc31f802f279e0fdc5e8887b179d01c600b8bbd1796088400c8b6f00b2001c06980031c15017600c8b6f00720172001c06f1796005c5de8007017a00645b7800f010a021c001800d178e2f4403b8bc304e63f8c5e6805d0e9a1dac0c3860880bb001c069801916de003c00980711c12401c02e4077979600645b78017177a061c00c8b6f001a005c5de8221000e034c1bb8dbc80df2f2c0378bc500ee02bc5e6800f010a2f1c13c808717a2001c05e8fe3178600341b88017177a0884069801916de06246de40af80ee00340018371002e2ef4110800701a600645b780af179203dc5e08181198102be03b8083177e00341b88017177a0884003801916de003c00980af200e2f040c081551cb61dcc0eb87d7048902be1b88017177a00645b780af0ed6061c0aa40af80322dbc3a6807080ef005c5de822100322dbc1b880770ede2f2203dc2711fe901be00b82a5071d005e003801916de005c07b8bc1032a01ec5e2806f1bd602bc1b88dd3178e001c00b80f7178203ec5e9801916de0d3406f93db04d20aa45ea80b51ba9037e03d8bc5015e0dc403787d1000e005c07b8bc107460f445e58217115102be009800f02e2001c00b80f7003206c203dc00700322dbc03d801680df1d34003801701ee2f0406980192a29005e00c8b6f179202bc5e281b70f1e005c3cb8bd2802f01bc00b8bcf0aa22f5c5ea8bc900322dbc00380f91782065c10c85e50499005e5e480af178a0c64037853501661d343ee8deb29fe0aac00b8434816700645b7800701a621ca057c01916de02bc0038bd90166055c5ea40b38026003c15d8170815f2f240378b2f02ce02bc5e7854d0aaa09ecaaa40af82f6001c069801916de3c3c3ee806f02ce14d40578bd70032001c06080b30c7e26e2059c4c10fba10da057c06f0a6a001c0608019001e2cbc2a585531ea609ec80382bf096a546203bc007003201ec5b7406f801e004c0b98007003201bc80381b080df003c0098173000e006403b806f179101de00c84dd001e004c0b98007067e097c07e406f81ee06c2003c00700de2f4a038c03921cd001e03b80b3179e019c0038071178a0c6400c8b6f0ce2016400984c901ca034419b8bc7010a02bc70c875101bd02be07280b3179e019c264801301a20cf45e58337178e01c45e28225043a085c0578bd7177e2f046e98ddf29d903ce10a8bc081cb2f6ca79800680ef02cc5e78067000e01c45e2831900322dbc3388013096201dc0ae818917963ffc5e380e517a603cc5ed844d179a00e4704874d17b237ac3218e1c81cb03945eb800700e22f1418c867100322dbc03b815d179602cc5e7806709723c745ed40f381ca2f5c0038071178a0c64338801916de01dc0ae8bcb01662f3c0338f1c81cb001c0388bc5063219c400c8b6f00ee05745e580b3179e019c00984b7098a12f45e98bdb17a20cf4703407781662f3c033801916de001c0388bc5001e004c03b817102e60dc42a88bd7096e131425e8bd317b62f447038337178e374c6f5874d01bf3dbca9e407781662f3c033801916de001c0388bc50ce2003c009817b00ee05e42a88bd7096e131425e8bd317b62f447038e751d960cdc3a68bcb1e662f1a059c00f0026039405b80df016614d40b9807702f103960388bc529fe001c18c801916de19c43a240b381be018c07284bb01662f42072c00700e22f1418c867129fe084a059c0b317a6004c703800700e22f1418c801916de19c44068bdb17b20cdc3228bc71c3a1e746f587e70e9a10d40048f6c81bf001c0388bc5003203fa059c00700e22f1418c801916de19c425a875a8163162c0e740af80e20dd45e240ad84de2f5a038c071000e0cecaa9407180de2f4c0328bd9000e004c06884cd2a6d01be3cb80079792001c5ec405daa4a2f02003c01916de004c003805d178a019412582c1178601bc5e7864117b600fc079406f80322dbc153867880bb001c00986430c8a2f6c5e783311d51001e003806300ca) (q (ReplayFast.packedGroup 6 0xdf608691ea82b7056c1c74333856e0f5c9cc4331887a1c2427f86e50846113c9d3949d1b5e09ec017432ba2b639c2190c3c11f890c7e08481ce8637042411381ce863303ac18bc04901490c4637393af0db10b662dd90f485af1a1c18884d321a10b36346910a856300b4174833722990abe31180b4855b1a3c17183108557137c35842a987a248a40878392854f508c92f8fb721264b1213cc427227909be30992e084db1c94257426ba2ba3ce2130c445049b0aec330424b888a43b2122c2610c0508960158021028500f68a1803d0ae615d4573422380ca0cec9154215a8ee51ea0fcc4d1202d07c639183e6807b450c01e8b08820313a46a3403da28615c4576400f871e04040f88031058a003c0f8810100620e3c03283e5044e03c40e781d51f9609e466c847500f24fba007c1f1020200c41c7821503e20404018838f00ca07e40eb815b037209640fb82c5056e0b0c75080d109a6003c0bf818b18b2313c3548c56801f003c0c98c7719221aac647400f9842003c60f8c1d18560ca401e42218442308c0c88b92844305fc0c38b7e83e3040411081f103ea060210fcb010b7a2c4a0f8c221021204040e7822703010406080810903e20404084838f0312087c0e7822707ca0fa439282c11e72050c5d88146843f0404110822300a200848a7838f0576089410f91b8844b0e3c15d81891fb63ba2111c10103ea0e3c1f2810900ca062415982c1279e3ce486c4221871e08840fc81f502b5088608481f18e7a0a448fd4101871e04040f882158e7a0b141f341f182020e3c0fc815b03e2089c1098fd683f30e3c0ad8227234907c611087030202265c0d98461071e01940c494071b4a056c113825903ee07e410983930dd21c1c16282b705860f9c75080d10e4618dc4b1846b0a5a07c42c28d131822343410a84831ac9085640c82150fe626b4421898a842b205c40c885f0fe61c546b2866d108626aa080c21f042a040414882250446073a112c73d234104060c482150a5e087c38183710442265c12282250422089c08081e583ca26b44ca8563133d04065da8c8d19fe3154657810101ba40da122c4c7099e1152112c38f00ca08947e5833319b20d3c75e83e507ce3df412c8ea10e46073c257802b08f5089610f81d5044700ac1b083930e0e3ba2110c2330bad085610a821f83121c247eb855b06ba0d8411981d4842b176410a855f08b908562ec83f9071e01942498495092e085402993a7043d08561698215043f0e4c38391b908b90856365835d06c23cbc10781d284270d749f841f192d607960f2932b131d07962b7898c83b726144c3856f131506de0db8c63030e2e8a0dbc19503062e5a0cbcd610bb9062636786d707250616334860f0d62422c315407b80ca01ea0c0c1db170d05761e1922282b30f0c4444157883615ea0aac6cd0d9e2fba098c4f92695045e34582e721263caa082c565242903ce38386d101e604146df8abb0cde03cc38386d1020a1c14557836d027e2a9c08d89f681cb1a3407241058e0e03cc52840e58e0a1b3c77d8875037a039207dd38707d903ce38286cf073203cc542896501f615944778a7a81f70e6407989650e0a1c1c07d8a95020a00e412b87050e0e1b348ec807f034e4a947f682090e561c9431a929f07d9041606386cd02461a2ca1140ff877e298207dc39912ca095c54286e90d9e19bc38a885d0ffa03ec08d8133287629ea07dca8501f629bc477921514f503ee03f85b301ef4dc40d340f38e0a1ba4368836d0262046c09f898f265636fc4d48fa30e0a14744cc40df875a037c8da40e5a016177206fcf55257d02e611c85dc816f1a3c1718686816b11c479640b3814603bc6be40af8e4a1c8c25284ad015b03bc0514077844e3adc7f0810924e901c636f8d3880df1a549cd405d96061cc202dc6d50d9a0e4201cc693052e4462018d1450316066c8b34019867a406a00bc061273d0056392820e80271a9c2698686802302749f7400d88d6001e3468f6a800b125c70d4003802e2ef40069545000e0d3c006837100222f1400c8b6f00062f2418e8317000a2f6c5e38bcf1a3e3d8432b90e917a100360088bc5002e2ef400c8b6f001a2f040c08003000e034c0078013002a2f2418b831b178e2f2c13c8e7500621d347688bbe802b00445e28003002e2ef40038015178e39ac2f44015802a2f2c0088bc5002e2ef400c8b6f001a2f040c0800701a6003c009827900622efc3e98e80802b001c07d8bd300222f1400b8bbd00322dbc0068bc10302000c05c80b501a60ca43e98bdb1c121d3400a910e80630ecc8108feb03aa169ca6f4011801a000c0078013064a0c7c5e58bc700222efc1d9902121be0752008c017177a001c00c8b6f001a2f040c080d308c50036001800701ee2f2418d8bcb062e2f1c18e8bdb06322f1405c80b500322dbc0028bcf01661d34a8d81e517a90016001831b17960c5c5e3831d17b60c645e280b9016a005c5de800701a6030c00c8b6f001e2cbc32c8d2b07020e2498681870a6a542ca8d874c8007005c5de800701a600645b78003016e00140069006800b000c00c8031000e03f45e08005179e016c0188bc90022000c0028bcf0072555c5e14039802e2ef400c8b6f030200c45e4800701a6087c0188bc90022000c0028bcf1a56554a018c003016e005c5de800701a6) (ReplayFast.packedGroup 6 0x159c2b98ab48b1f25bc551856d155912a6280850f0289036e078822b00c206cc2d38bd908fe2f6c5f6847901a2006419c80db121616648af86d30dae1a0c3478793258e00bc0d2927d1de60a0a06dc1b317b2018407885a717da036c36386751ced036e0d9806101e22f645f6858f0b6e169c5ed8019184e08ac0688339062a407423c846108fe0f1c34187230e4e1a3c3c992c70082069412e84f107ae3b842ee85350e2e0b2c9ba82851de60a8c014826904ee43642a7840b01b628845f792510c6220bc10dcd251021036e5f78bf70952036c60982ef19dd036e10d8c0118f23c8c06d818b2051086e07382ef043512a665e8ce319b631cc1bc882a8437305c6058be517f23024815821b031612a25fbccdd181e0bbc6754bef9aca204443e87ef17ee2fbc2424bf7983a2fdc60fcd110d5633a260ec66f24a12fde40888831052461435486af197e2c825f7c713290e1aa4357818b18f52116177884497db169c5ed859d0da600643444bdb88ee166c2ce8f1d0da61a225ecc5a701e201841d284770b36167478e86d30dae1404287850d059a1a043478793258e00bc0d2932f24f92f5e2d085c90b352f56103820f0b4e4f4206ac0dd01aa2fb25e9c2e3184d2f46206921b20e12f3e36886d50cbd2f362558e7b09492f2e26990ce97930b843119404978f0b841414bc588e2001a5e1c50502852f0615982ce977f188c1414bbd8de616ec39a4783848615c43c14ae795ce21725d9c4df0d6d2e8e20e8fd4973747744e84b9782ce419a5c9ca8d0ade29e25c3d3a7005e188c85a4b858c1a215a5bfc4d308f52de62e794d696df05b408c4b2f8d4a3daa3e5c1b509ee1f2ca294439836a10e2589d3a716252cb61438295005d2c4e3848dd729b12c0627f867695cf1ff482e4ad792d6274c08e8a80890719b42414a2b8d320aaa500c57315ad263e238912a931b058488b4987836639024c2ce411cba367a489c2c91a3e0c2a466c30321fd22a67b182c8914b347c15f833b184d11362269116913f0f0452e4889822242e243dc87b1399074e0e9859c90f70f04530487789f2170c2a0487387923922438c3c91b3d21be0938137005d21ae0af8f248ca703e4329458b8cd2162a154c3610551219e37a923c90c31b94a5c423f88da514206cc0d9047d19c62d08cf28c871cf432144ef8e7a19c2122c4ef04890e9603083a490b312d4788484d8b5e4d22234c5a108d106860d08d688f1700cc3c54491898e124229bc5371a0d21062d18fac863307fc18c431b83ea0c6a40ec4ff176508be1178dd0903313449f148178a0e4ffa408cda9278d20361b093b88ff31b6c8d447f78b5e4c523f5c01d1dad1f9e2d590748fcb169496047df86be49ba3edc6810d0e135c8c347d981d638023ebc6db15251f4e07591388f87013c6d147c18286051c028882c8bb3094c1f241fd876602fc06093d11d6e0424a6f40b1846604240fe80b0864f0c9c2ec47b58d9e45e23d9c13d0256455a3cfc5ab0d2213a496e479d881a15bc9cb479b89ba1184a6847998e920aaa3cbc74926391e562de942e8f234f5c1f2478f881642823bfc34f27f51df61e491d6876b1a541da91fd25391dee382850724611de62db8d748eeb16f41e48e2e8ee716eca1747718d3215fa3b7c45f1de211723b6c34b07c9065e11681968ed714044774765826e108c2974763867e4ab23b0c6dd1c5d1d7e36f8fc88ebb1834315475b8316066463247578e7a16b467d82908eab104c2954753a1061c523a8c1b525d9160e27b905d0b06046c99147478e0a11148f64745852e2e6a3a1c7331af21ad239bc6df285119e6222870509fe155a338c5ad2175199634c8c588ca7133400c45778aee19da323c7fd0a3919161e187408c8716a4917464184ca182a304c693069648722f4c4e11a3e0eda2f2c6d706ba0d7c0e6940880b3020402c80d52221176626186471c19085e10c821710f1175e9ff847701a217162e993be86030f0c0468d310601164e08883668b1b11c49f0850f028a014402490a68b17183c8e49217224516163438681066e1a9a2bfd0730d6115ee34c81848af316bc29545778c02379430245558c2649722a6c55d020e3cc22a4c2a52685145616484e186720afa24ac6990929130602081a6897b206c40a886d1046079e0f385ec897716ec6d944b987a20d745fb44b78d1618f2259c5151a6d12c628388748927178c8e444838c1e1bb4358884b109a20c441e948488ff02d43698efa831b120c390818d067a08e423f84d9092602e4694860a8927120c36587210dca1c9c373818d1e3a0cf411c847f0416083c08484d90926453c71e8f150386391c1f683471a6a3fac6d7801f0291124e39094252925120e0c68f1d067a08e423f820b09260f6c0e191710e7a120a249c18d1e3a136424980b90e7a36e224acdc50e6d124e23f820b041e04241e893d1031a3c747838f5921660e042229182831b11fc105806700ca08e419e84d91e0e063438287070bbe070c1ed448389de182a23fc5a70b5a45c2183c01f028502ce30a80b50d2218f4853804b060e02ca231d4d5213a05b480844399b5210de43e87c7102a4d1c1d4443587860f04515443380ce4eea218c6df1149074e0e681d30466165a217c9d114fe04744b443f181d602a21d2c0f1215d0e7e2af8d4108ad0e3610580490411))) (q (ReplayFast.packedGroup 6 0xf746228c8082a74adc045836f00ca019c1b69183050a3ebc6d2889d0db624ac0c883dd02a6311444b88ff120234cc6684191a56e0d2c44e90f72892223c4508ccb1145054e03087171756311c0c8889681170194031808b25be0e3c79c9435078e0a140a9853a8d37060c785453b925e389c498415381160194031838f256e3ce414283df07ba50d496f889d00c224ac0c088a11076228a06ac18703062e92045c89d0046006c0a280bd256e0d2c0518b89115a223444b88b711320de41bb88fb11d61a5c44e889b02a64adc1a5888f110e019c03280610a762ebc48a8ba917ea228c1ee80d501161a7434d8dfe91f74adc4eb833f11f341cc3594899916e227444d92b70696223c033806111f215a406388fb011a2e3444c48fb80c62f9247cc8b711d732dc42f889d256e0d2c44786db0c8922de44e806500c219bc167829b114122b6031806103022e241cc88fb0ada4adc1a588b7115a2274011801b028a02f405180c500ce01841338c6b030e2eb45b9853f011a2ed447c85fb11d531ae033806300c22f8c04688f9171b106c9b54b89913a229c48e890502a24adc03180611712066c0c092b700ca018c1ee8c7d06ea31aa5c4c06500c601845c48375171a0f740c04cd587ba0e3a648c4f50ebd227695b806300c2324444e86e7116206bc033806108ba116c9bb849b1e81324644e8c6980ca0184634492b853619bc49548cd8e7a420244ecc9100c6018444e88cd035133461cc942711f5331e34685ab19ad33069348630997f0e644494cbd8e7a387a466c8cd226132de4eb87148ea30f043a84cb58b76160a64fc68f0d052f8627b873697bf2f7c5f04c9180c6018413181ae98ff168c7f24c7b8afa11ea495c66d125531e63378669126131ce20584dd0af53166050869506250c0e181806700c606a487d8558919b04e44664ba7827e4f2c5c84b8d80ca018c0308ba706f22e32627c717188b019403188d4988716a4300471780ca018c38b8cc698830b343698874987f183c334862a987b09649c14c3b8dae2fb461cc2e7077930c602892e298571b748e54c21943a0f0c4e749d78dde1bc447d49bf877e0f044df48b182724ae445886d71842275a081c6810d0e0cdc0814c2387863552260cfed0981275e3b28a070826275a610c3591161305e2d8853294731b949c685270f8528c69a08a390aca28c2605c02b004636947798f3898131aa43578cf090234abc4088a8c980302340014bff8e12157488b86d703c92ff636e86df15f52fde2d485328987348429841e5a5de463201ec03d03c9017e02f84c31c2d14be437852e93af34844eb4bf18db22fb62878bec97df2ae428491de97db14340174bd98e4a0fb2080c69502012f5e086916c95b3182c116860095431854522cb2f0b0912862508e00948702dc2698f9c944b0f044e94a238d1e468a4ecc68f0c460b8434149d585c63ac24c5c29306dd252e0e5850f023124e611883b1183520ae75e83ed04be0062408c5c315091e4e310862310dd1d866be92db10e91c5e1bc8c8085eb01840219412851b071c2e9828c840f1cac34241a58246081a06dc22b01e2036c0d2807f04cd09a6283855a849f1b3c36685990e561a0a0d2c1b3049e16dc48580db034a03c411583c700c216843c682690b3616641d284710d9e1b4c36b850f203a034400c86830672309c391868f06da098c0b983d71ec618046c484510cce0b2c142871705ea1e4c001876116fa204462282ef187d20466b2808d0cd2282a3b0cc1d0ec11e4e85e8ad7085e19ac3b0c58f0a3a20444af42f58e7e2b5c60e82f502fe323a39fc00318760bbc6204717a9a625342548c1d18ad12a65218e27148911fe31084790d11093e03f824e85eb323c6708ed3199d0bc63958686849f036c078822b00c206cc1338269246a37b4127426988ee2f5a127c1b301e208ac06d82670f1a34241ee85a1034a0f1c1ed80cf066a0cf419c847f184e3d8c25487270d1e19d43448479049e1b3c36b8501224a0db41788045054609a438e865f261a0bd40018c3d1d92310a17ad0bd15ae10bc3358d0519a10bc638b94d305e22ff466a82f519690bc61788bff05da2fc2178c2ef05e232da38bc003187230f439f8c42849f06cc3c685a1047a16642fd852d00f23d8c38d824e8a3b15cc2b28960849f10ac1658455050a112c5e7865f06da1ba43b087930a3a49446d4887d1062093c41587130a3218c2127c1e1049d19d636986750b3912a619e833512710696078822b078e01840d2804304ce16843c683dd095216742cc8f1d08ee16dc0fc8f2106720f5c38b83a512733e7c73b471781e2069438d90c704ce08f4393868f0d161a3469686750e2e19dc22782cb0cc235ac9c947178086046c0a2938d0dd2147638b851d0ec31d844a58939073227524a5c6db13160e644a583c31c5d262e55083c11c5d24ee1e18a228a3b1e4c4158da91c5a21f41e083c30ffa1474512482b90f219bc4ec8399127d1e4e36f879313ca26fc1df8e2e8f271b7c4154717929a163c3c987130ec21b7c38b856713f620ae21a8e2e8ec327d457d84350ec11e4e415881112721e4c4ca48118732062c4fa881115b120ae38b83990ace062c4fd8add102302345f247178e2e24ec4cf8793878638b238bc56509ea250c4c589b1081a42422c7c58f0e2e25e42b289708e2f) (q (ReplayFast.packedGroup 6 0xaec1ca87eb02a631a47a193fc93f319b49138a9a90ef16f4731469d86aa36948df8d3c8a8319b46a9870f0e261a7450487070c360aec6a2865f27fa27e434b842d0b7a219c43f8883101220a443b8541230a27fc27a89e9120627c234ec69d1aa51e0e40693c88f0320fc731469d8cda1c4c38686db0d3a1e04369861b0c422b444d78a9b1a7a0f041218da5021204b457c878326362c5c77d8d648f0319b43c08d4528c22a6c9d08355216a536a6a2c2bb25a11e063898d6b0e0e0aec99e865f1a8a1a5c54389670b7a47d4433469d80fe1e046ae8d5f0dce0d541358da51ad61a740f247819ade1b4c30d8d6b172e059c199878104be094c88b84d501a135be03f8d691ad64a6c0b383331b62339412980d1088251b472793352742530a6b5c66d0e1e1c4c36d8ad1161616f4a0e8e629ad31c1c15d94a70cbe0d241a786a31ad20f640684d6985a20e3c1a7816301a1357e1598289059d357637387070c360aec99e880d11fe0b3a6a9c66d163a0aec99e87070c362a546a2c6e7101a34f647f8f389a73102c3b04d379fc20d5c1b5828905321b9c30d837d24b934ce395852a9a6314246324d2d84ca36e2695c109028934a626f90a09a4324745c648538b66214a21bc3c10792505c2dd81b5086d34661158dc704cd15de27f85a90aee4182688c3c32859341e2e382689a0b11e43404cff814216cc1054cfb879234943e28d9f0b6e514c0d9890a99e716f443c4cf186961d5e39e907689df09743ab84ee897b16cc25e4ceb8d461a940684ce98d46434c2678f6a99c71b748284cc18816330266ec34f06920342185c8a70615336e5ca87c099b309e40174cd781c23de266ac22902ed33460dd8346999716c464e852d0a0a022e045820c830f2edc0c38c8e997f11c482b4cb784624a9a640c26501a130ee07680a88037006c61d4a39803628e2261c01b098531e600d918898d7006c8d64bff80362ffa5f8c01b17e12fb600d8bec83cb006c0f2452f803614ba5f7c01b17dd20ae00d882a8f27006c3c94b8780362e1a3e1c01b0f852cb600d8b2c90df006c4374bdb80362f6a589c01b162521ae00d886a8fb7006c3ed47b380361eca2f2c01b0bc9175e00d85d68ca7006c329475780361d5a1dac01b07690cc600d8330822f006c08b41f9803607e21bec01b06f931a600d915698cb006c9a744638036118a188c01b0621004600d8010989f006c7034c4780363fd2622c01b1fc500fe00d803e8033006c00c4bf580365362182c01b06092ebe00d90c0975b006c9de4bab8036526a5d4c01b2385246e00d891a901f006c4074b8b80362e2a5c6c01b25750d1e00d83469713006ca0f4a078036281a5b9c01b22b10a9e00d82a693af006c9f7493180364faa40bc01b102d24be00d93ce9257006c9ef491d80363c8248ac01b273d243600d93ae89db006c276490580364e9a3fbc01b0fed240600d8e8691ff006c99f48fd80364a7247dc01b254123d600d919491d7006c84948c7803642ba462c01b203122de00d8ffe915b006c6d048a780363df2451c01b1bb5228600d8f72913b006c779489b80363c7244cc01b1e3d225e00d8eae81a3006c0684893803634a2017c01b005d223e00d8d20911b4c648bb48879e9e166a429c01b01423f1c8848f5b1d4208323cec66f26611aee206879d0d721aec837862a907749248d344bd81423d6c1068461250907862b9873683bb16e40f0905d17ce1fec0ee933283c3078425e92c88e2f16dc725469d824a06a22bcc2e324c602da29dc01b0386415c23c92a08a1f0c0c1d98efa8947136475f43038d1a11c405a86850c363c1a090c87520b61b4c2d28471016a04842cd422180362fb48d5802e839b1b640d4c01b1d8d0696092815380364d9a0a4c8530555031e2d284710d1a21d42cd8d3f0a1e0732062c68f0e5902f60df81a481174fd41074067803653140178d2100cb105c2bc406387660742030c01b02764ec2013c10702e500969db8172804719a441d401b8e36022c033801b017a009c063842b0b662274012911d256e008c3468f1a8047031400d889d017a008c012814900ca018c030838f0302054a062d2b7017a2274012911d018e019c00d80270856031404540c78036227405e8023004a31a40a44025804a031c44e90f711250096063802500ce02f404592b7004e006c6d28faf21ee10ac2d9913f02a6128c78d40c780ce02f404592b7004e006c1f180c71f5e06a421540c7811609741814025a56e0d2c03280610036009437386e3018d06a6346911481932e640ca8c64818b0f8c69e406780ce018422d40bd8116032406285b1017a4a645d381a9105a177c27740bd8836108495b834b00ca018400d8025017a031e15182ce817b4adc1a5801b017a029c04585b10192018c030813f1b4a083c7b383dd018e40bc0a98221118a0e6447e4153913a229c45b8c4f112d022e44e808b0a76229a045c89d02a6022c486853b112e1bc495b834b111e22341e188b70db640242db8c451c5d14ee045889d018a02f4033806300c240240c082670bf611720a9c8f5113a224c00d8023113a050c44e92b700ca018c65f90f719aa231a045c01b00462274045814302a6018c0308030832319843854153913a224c045d2b7113a019c0328063011636947d7836d2306054c453891d120a24bc87b815118f2) (ReplayFast.packedGroup 6 0x7246f14ebf83923afc2cd86d71ea93afe0e4859c9d77007c1439438838b0d94285816b038a046273dc1651eaa15624dcc9b905a12c1e1b182be95e748b457946ed8dda39ea4b9c9730ae62a9a10fc21f0b762c1a75bc3bf14c528a60f08a289d5f085433589909d5715d44d74a29957a19ac55d49e3a3724a024dec9e3137a0f0451449e387860efc4f14ea9a47629fa5d0cabd0ade2aaa4a5c365129526465d089909d4f16c46cb8e9e974f04fc5d3836d1d47108c209890c9d43291c1df8a0e9d3f1c1422284ff0a9a38ea74ec5c50a0e457c9394e9b805614247984e998dae0d6c7984e9386d60dbc09d890c9d1b08e411a85589d13298c1df8a1c9d0f1c142228e989d0311142db86971d013a1620690a09d03476c9094a1187860f045084e7f80fe1c1427f8445293a1d9499a934d1411092e382824a933b45cc4ce4e7d8786270273dc6ef0de22aca737c399135d39ae2e38576959b2b341864e6781d60c3a72dc697190d37366e68c9c898316c46cb813304ae083c26082089cb3173c2bb4e4195fe2aea71fc14106d938d637587329c67051c0014e318b42074a710cbed038e3dea70fd4ab21d938769c681449c3302642554e0d868e5062702c04b009e083a31cc4210c710786702829f03c118e633b86390a0614147034617884201fc77486170a0635ca702c1e123020a6c3368e0507ee29fa702ce050cda07847ea840b23020a7414d868b24be18548f88e0d143e2a242b284f5082a40e41e183bf13a229941e889d69c2f0a5c7084e0583c20fde34586151faa1b8c38382bb21da0fdc4068e049c2b06fc08b4e118696421a707cbed0b2d383670481e09c170d2c65e4e098e121b8c30a868b23023f546f891f124be381c6228c4707f60d740814e07853a0a2c0174e05a232497c14e802e9c071a2c9b74df5911e37d2700c2630eae22661f486051132182a6ffc3d7071d34ce13181b08c7318e431e86d31a6537f61c783972596431c05f90aa9abb24046ae84589bef030406784f09b1f40bc6c784f09beb21bc8b44b7989fe2de26f8c6e30c2a4e826d1c3d91b4537461ec8dd09bdb4e340d649efa40a27ba6aed1b9094d2b36910830e8fcb1f942ee4981959a15b44c04ae99aba51945744953927e26240468952933b423c020845e93272674575856d132526762b98565133937a62ba85691339354e64e8d53105926a60d981ed878607b2483c4f50b7a31bc48389110236053c8824991935215bc4c84de5882624526f1cbed0b3d1cb62d0872c9bc300740534b11a4ca2c426efd0c7071d376e27f9299232638ea6ecc2510b4e06f485445c58a0e17126ebc2810d093756131942a9ba309441f44dcd8a02168c0e981090b39371e05f93049b7f108c02a40438846117c02185329b7b165c39486d895e74d4c5794da382c60e3a1c2c6d7070a1582126c35502e6041c1b64141828209326d0c5af1b1214b4295841710dd36262d78503111e21bc21385329af3025c0684bb1976214b228ec51d12be15b453b4bd58a022f526b5c23901a1078633781e09413104c0174641912619040684541a372116221cc5b10dae24142118fb88553110492341e183c215043368a091ad635e415485a9253238ec2098a9b025a34f2154c66d03ae1c2454d83551e7209ac6d28fbd29b60a241be8a41005605b415484630786341c5fa8ad10b6e2c5c1e384389af307842a0807f04c63392504c66d0a8235ac2778a089ad71c3c0f0488d9e86116a126c12d005d078633681e11616093450485410db635ac58b84f90b862a6c7de8a41078647dc4368751078e206c4468ad09ad719b45858d69135e15b454d8fbd14820f0c6b58af91adf13d439b4d6b9b4a04b441684131a7935a6131807f035e058c6b488931f9a491c3018f3708763bc26b4c3d7069252da6afc34f07c91a7603e94a683c31c1c0f082bb267a1a7454347c38b42182c30285cb1125078612687c3244e0aec38386db267a1a740f089cf151e298c605c4f90b861d420f0c70705764cf434e92271816273c4b38a7d14c613d41e081e09abb15b42b289908f87150438382bb065e098c99e89ff00fe1b4c36382cf0f8606c26a9c41310dd302e3728c9d0f82186c9c6432f86c25042126c24d0a821bac36d866d0e7a09741f483ed078e0f441eb83d906962b444498a411c960efc992424d8a820a4465e832f07b20d3c06888930886392c44d824c8a8315046a949f980fe04cca33461f8ffa398a2a0c5410c3e369c1aa86e70cda36946058f39023604ec44e813f267a2be410a89f916161c2428481cc93f319b44d786ef10ef41643fe88768c3f19b454d861f0e1f186c6a2461f8c3e27e42a08a87267a1c3c15d87070dde298c2de8781077e28741a58769165a0d849c58395078e041c3ca891109be08f47e38a7097f704ac017461f93f21504336861f15352f56372925b1dd91e062de86db0f01187e15d870704ae01fca5382cf069627fc36986d50d8e187c02d83951dda465c0af812f17a927fe03f8d688f6704ac261470f8ade15d42b48991133616c46a287b31c7515062a0870f0cda489c58e470f8a8219b4387922714111c3e2a0870f0e2619b438686db13f23ef46ad8fe1050a27fc52092291f96042416a8d3d02b242246b28e630b6e16ec58b85a50a1a2fea4ffcd5b05323ef4373835d0e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afc9b188768ddb1bb416c8a288f43333c6708c8f19421e8467c50afa3720fe423a909d89e21152849c94700f20dac1b78f171d460d2c37386d10daa0d6417a8e531ab60d2417486d70a563a4e395900a958319b433789af07322b02729c43f2049251e169836b1e720d244a38e931ca64202627c3f9189e115a729c43f2952116c22e8411136f1334817495199d609444db8561113608cc4a849b7a7a63b8c4a8c3e90e461c94343820b08de029a4a7cb030d322c8c88d8b2092931b4436b8e52928f0b3c79c83492102356c1b5835906960ba436a8947136e116c22f84430cb23fec81749479e720d24840836b06b20d6c36a86d71e563a8c21f845929521024266846f205d24d64a389351292254421b894e8e031a34805413b82761b9c3808c7d0db207d46b8837ca12334d46f9833b0d1127962e68602937f11bc7804435937e10d44f2508f94162c645699065158542363789154a11708e41ed4c4d989a0e4249dc6db127642b2841c5d301a142061b582cf06b20afa83fc4df201d41de6b08def07c941d6270902d057d41ce6f78d6120fd41be30d9067a38234c40174bb7a19e1612430c61b10c11a6e5db8c8f1962304c34d8ca0a0b311d42044195932e344a0c3cbb7032a061c8638cb08ca70fb432983e6a0a30c6c8bb50458d120cf48a950399962060c6474b99830e066c0c58b989be7404c34387231be607c281bc2d11fe626e4270873d205940c612a83ec88e711cc068499f933e170c4d34e439c4a390a816cfff07c940ae0c38f269c7f243471f50298b5e12b2813d3db1d1540961629182a04311bc503501d923a35fc34386890e4600641f6501b857240640688def03e1406667582b91ed611d40685017991a0de4666501184a60342805c0130d05402623a8680a00f0cdc1744e8b998617fc00986211aad330e0d4868298fb1cec1f6493380a238722fcc5f91d15035606a837906ea31f206ac9331985032606a80c899df33bc0c34d2b9cda0fa2135cda504d634ac914493b90ba1ff442f852312761d027ffc0c10196099a7fcc6e706ae2fc2793cc8f199e0de47934cef92fe0d546a440d99826338406c8cee9feb0db40d881ad06b6094c0bc43a1a08a0e8276fc3791dbd3fce16884e107cd36e628a83e696eb0fb468c83e680af2e9402b8b749a5b1cf46964d179bf236e40514d0f9466345c67786ad1a1d3fbe36a8408921f1a544874feb9b3649fa4fdc99f1612090c4fd4def819e37ba773c2391dce02e27f4d2ff0d6d3f9607c84f09fc708d41f44d4986d60db40278d489d3311143828e990aba0dac1b6850b273926de4db836e9fb710347bc4fc98cd2183c5e84fc5a6c2180a7dccff318d22eb27dbc1c1005d3eb637785691ca912ce36d84b31ca93e8e20590689f3f292c52886bb14913e661e491ae9f03072c1de4f7d8b6e49327bcc8310ffa18ac35e85209bcf137c15594b1230a1adc794831d0432379a25ed05d226e046c25e4f778b4652b2779cef314ee15a453d4f738d2a240425242df86c60b7c7b8c3bd24ae0c7a7b7c95f0ade25927b6c46d0b393d9e16a83a69ec34424497806e9eb300e414b869321fa0c327abc5a929592a9e5538aab177a2a927a9c12b16593d3e3688e99087a2432196c32d057d3d3644782df21c939660ba817702224f020d2c35703490e1636883848d7715bc35d4b7996f239626eac73d1ba9018e11880628ceb1cac33a423f8b4a08fa5fec6db17f922261c18888909b140c42642d785ae1a0a2f2c3610bc916362d2858c96fb0d54a6d4017808e005a565c6d32789175e28385d68657141c19549efa7ee53724f6c68f292d264e4c98b7c93bb27bc2b7856913d926de0288f16927726dc1e0893a936f27741df89b692ff3654a10817492fb25f42b2857312fd25f64be856d15953d1634a809923753d0620486cf0cc53cfe15c834505953cc6382844509fe3cc279ecc1f0ced3cce03f80f698cb141c6324f2b828223fc1b74f2799c23b7c667424d86aa1c1c15d8391072a08d41264f238c1a1b5498b862c940f243450341538dae14142818152983f108c2098141111e45a2604c4450e0a13fc2a68fd0947b0a5c1a582d29467302460f4a2781ee16cc79144bd881612f2501c1330b6208224f0ca03078628f24ddc9bb13c20f0c51349bb877e0f044dd49f194660f0c4f847818dde1e02792c5a91d3d39be9aa935a96ef19b43378e6e81ef095c07b461d8c3a10fc208850d16ed1d8e3b186b49bb302fc6ec4f2384ae4a940d380a71fda36ec39292c6886701fc7e6924726e610cc503ca070052054a154c4e305513c8609c90609e3f098c466807f1cd93c7611c8fc29e231b541ac835b11d64bc2184c3091fd13c3e0ba8d950a0a45a20d2c1a51fc13c2613188cd1cdb3c3411a81ae955f0a648124a1186960a4c84349c38cda39b2137c29d04dd25ce50889b5077e270a4b7c9730ade15d44b74aa395462abc5534aa38ade15a45514f0594a215bc5254ef993a20f0c50f4e7d9cfa283a779c56f1de315945424eef8e0a111499a934d0822107c017816117dd3bae0d88107035d3b860f0866f15513b763378af29daf108c02785329da7223c3aa8143005e104c26147558a5a1d54437480f888a203a768caff16213b2654a856f14f92abe2b28aae9d8f11449434ec188ba117c21f842a9bc7) (ReplayFast.packedGroup 6 0x1c8c1fe83c71a3235fc3418651145219bc4dd89991c590ff602082930536092410d86ff007a06445ba87230c362ff414c8145021204344bf83690dce0f9411e8fff20261a0c32887a101aa19bc4dd8ab1241a2aea124c21b00820da414486e702a604b479583fd0e361c2c12443fd825a01041448f2b087e104c14c845b08aa01f416181fe84b741441f2421b832201041b482890532086c69b83fd028a352408483bd22ee24ec19a903700fa0344133844107da445c2ac872304b52aa64d98afd0ae22c824f9c9f31df616324f9cbfd13e508564c88e270429283623b8f5e92eb046c1428975155116365fe858d141a26cc57e8b1b07862f82554d0ad10ba216c41887fd1a4a1bac2c54a35895227ce4a3858da35e389c2c649758dd642b442e8865106220a408d828510f239548eb85b7172a1c941f6823d12a21d2c35e862d15c252c458e495193e60f0c51a494795ca0564506458d99ce282a2c5d1d70b161d2c82e86bd0c5a2c5a2c5caa715ea505c57743fd80820a64144837d025a3cac2098205087a20b439283ed1ac20a366ac91908437010414c828903220da41498b750e4a08140a28d491d320ff41468b95206e01f4133858d00820a4c14483e51afe40dc03e889b078e16dc83a8b750e760a6c5fe90771d7213c422a842d0b16343c757821a8b17010414d8bfd052628a42c5821a926b10d4717458b9322162c10a48ff85362ff4149849d01aa26ec3fc8ac287fb05140158b750e4a1c8c83b903700fa37ec47f85db04ce15641f28451089e3bdc6bf84af07f923fe06590130d4e0ff449a845111fd24d66fd84af089e23fe88b900a87fb11ec342421b886a086c42a4205825a3cac2099298832301041b482890dce0b1c1a4834f05820814094889d07fa153c06888ff08761c6c22d845d188e00fc0c848ff8a9e04a40b8843d08ba225c2ac454f837624ea1fec041040a22745d382c1069e0d24163829b052640542a7897f0e3600f481583fd03021f8c3f58fc301aa25e433789748fd714342d381bd1eda37621fec25101a210ec22d845d189e0ff401f86888fc717544cb8c8d19be3b7c66645d38ba619a45588aa910ee2aea2e9cab3157a21dc5554499893210222a7c041040a2274094834f058e10f422d845d082213c406684cb274911ce2e28473102d126e58d905d15f9100e208824f92021162102c04105820d3c163828905360a4c14c8e25040a23fc71f87eb021a042424d824f080645dc1ee891d099e110c26a859f0e3600f40c0869b132e405c4bb4403849e126c10284030dfe41cc225440380824054127849b040a23fc084810d05260a6c14482991c7e0d3c163811b050a1b9c7a484030a9e46e479b859e8a9f110c2c684f11d81100e01e83111dd2102c20143118886186c806424f8936010410288ff02120434149829b0fd60a2414c8e3f05820d3c1a482c7050a364c222844117fa034449d9015049e153c11682390ba6060418889350c1a251c4bb80d51d5e1f8c4d8494797fa40ac49e83c30f9e20d431689911361093e020820511fe04241a4834f09361104068893b202a11142ff810d05260a6c3f5855b1892093c806449d85263c8c41a849c92770f548bb47e38cd219bc5068ac51636419456a449d90c61f3c85684348937010410288ff02120a4c14d87eb05120a6471f8349058e1b9c22d845d0856123c24d890109c612747108f1b1e5e45dc11d90150baa3c5488b8ffa8ddb1bb410f866915fd1bb610f8669162114fe43c866d0cde2be458e92eb162d100e5fe84030a7e10d42189475211d14fe29f843116ee3b8229fc9c307822b42201c93b086a10c46aa8afa840b0104163836905321b9c015814502a6104c38d845b087a0812124c6210db1081621f8403272507fe0158c690cc23d0426680e788de13c2020c6ed0dce0dbc1b586d10daa0d6479c894705ea01e403e8d911e220d6c6ad8041059625440eb8ba718b21a3c8d1830d040a07fc68f83e5203633a431f843f1dc608e410884f121d208844a4803d0a7e039c5818ced0d5e3432073c9991a0233b46858c8d1a1a32bc76180e7030609243f14999932e19bc1cc8e408a7f323c6588d03257a344c29f81831331254616586e706de0dac36886d506b23ce44a382f500f21b5c6ad8b751e2e41d43918ea3087e0c34874840880831bb4373836f06d61b4436a83591e72251c17a807d0dae356c5568951059601042d38ab7057e138406580cf07ca17747a88598956f1b5c15c843f295218746ec80d1044613649c240419ab61bb41658d35155a0dac79c894700f20d641ad8041057e138419d81f1198501066ad82cb0dce0dbc1b586d10daa0d6479c82f500fa0d6c21f901b21a609441f683e50e4a4f4480e820b08de01024a8c36b0da23ce455686ed0dce0dbc36a8359128e0bd403c807d1ab610f41658d3512a20afc270833b03e21a0a4a8c6d50da21b5c4a894a8955b0dac376836f1e72251c03c86d71ab62dd478b87251d4614aa02ed3631606017443e8883285a20a42f68b1e9453323c793818319611bb68498ba706d6251c373836f0da21b541ac8f3905ea394c6ad834906960ba4162807900fa364478886d70236402c391872b0d1a3d3c4bf803d215e1a2434b85ff019a37bc1f480d5047a1bb47a8859c8ddb00f47fb87a1156e1bb455a8979155a)) (q (ReplayFast.packedGroup 6 0xb0c1f68d610bf21dba055c04105260174058826b05120da46a48b7d0212043409d81951afe0f5c1ec83c70e0600f4126829905360a141fe8201025a0e5436686e90e0202ac064412d8baa0104161812c832b093413580410526501c102412d99de0652058c05d00820a64144812d064e48a41e88d3d02a6104c2c5852b0162118a193c12d00ba04ec126804105320a4c14483270d9e1b342c583d71afe3a4c504852a8b1704b40208d3d082614ac3928ebd07d20b046ef432780820da40c883d902e60e5416183268a7f13c43b7432785121b9c69e8c4711190ac615881db88de3cb2064c5d5078e0a1406481db047a358477b8215160610d4717894f16d5085638a885d106239544dd91991379076e0ed83ec81930b1c1ee80c8840b0e3c1608d35056e07c480541db8e46402a064c5d50192265c60a8bb919663c2c6514191989a431c1c9413b80ba01041b4829905360a4c14487091b2204ec5be8d490056142c589839507260ba416082c305760f640c8826701f25354985845f060610aa0c8c3d9078e2df40158b1305d2142c0848bfd0e121b9c1f6872517fe53540c0930b088216dc181832b01a202ac23080fd09ba06444ab893d03b602341e18d5083231a6c0c881e1086a39a2100c1e10b1a12a20c8c9ad23ae26aa09dc05d00820a6414484ff027635840c883d9040a118c2d185da832301041b4870903220a2475e820483230b04a38413b825a0a2409d83ed0e4a081209dc29905120b1c01780e7882610f422d405d80820da414c828900ba04ec19380e717da037a073c04105260a2402e8061064e153c07383690bd204ec4bf813f03220a6414d86e704b61c6c1e9862107de1c2c7a18e83080e0804346890129a1080601e83c70baa046c142858b040207d473b83bd0ce614fc6468d01042a333229fc03d0a7d162e1f687230e4a1a1c2c283b301864d4229fcb030dd62c0c376848fa15a217442d88310ffa34942c543278dce0104144836900ba0644073829300c204ec38d870b080e0c9c6bf8def1dee0de63108688864f01840f882818c42123a10ac379064e345209dc04105120174030829906fa0a0409d8479236904ee02e828100820a4c0c8836905120184310813b0dce0a641be86d90dd204a42a7817101ce10f409f811b05360a1412d83c70ab216dc6b18e3d103245343448681076642ac11e853f042a2aa48e48e2710fa2c6458f89b115f61ff482f453f8a7e2444124453f958221e2140c05d02520a042e281710b4e01041448061087a039c0c88acb0ab2174423c85851ce21c8c7a883ec8503010414c829305120df402e8061087a0644565853f03e20f9412891911ab238f406784d105021a0a29fcee31bde45bc2ac448f8d021a1c19b8df281e720c43fe80f284932bdc56f8b1f1f922c82079c49b01e646644d840f38936466458c8b1f20be2bea073c04100ba22740948ba703220da408d828905360a6437386ff18d210fc837803d01ce153c10d82490d9e0f1c1e980df155a17542058411188a123c34086610e460b0c1f68ec1047a13740798b0319da344c3558d1481e71ba407985f31046209441087fd10be349429187151dc226646cf448f8ca233ac1d2c07d05a1039e373804105320a241b4805d0252227421f906f03220e9407343fda78616621d2c5a704923b9c11040e780ba1b9c020829905120da4094889d18d20644149843f043609246f78d7f01ce31146f980cb27a24112073c6cf087e196c204845500fa039a124c3e503e2094412c8ceb2032198210dc43f1d0652ac331405d832201041b4828905321b9c10d8249028a043408483fd074a1c2c02e8bf1091e0ef433f859d0b3e1c940cb83ec80bb086c1fe804106d2064414c8249028a04241d2870b053600f40868293050a1b9c02e825b077a38741e382d50cfe14fc4f984a88a7f1b9c3858e1d028a04241b483bd0cf6096c1e983c7127600f4015811b0ba6102c215853f1202265c5198399215a217442d87fd1a4a148c55345d3807a05140578ac112e902be05789011c86129a02ec21b0baa09241fe804106d2064414c814502120e94385829b17fa00f4144907512fe046c14986e71c3a174c5818ced191a333402e8379093a2b0a2e9c03d00820a2483a897f05360a4c2e98d191afe2b0451445d38dd6010414d803d051241d44bf829307ca03547ff90130fc6174c47f43a580820a2439d8c7d07ce2dd47f98d61074a0ef21fec041053209240a28109043606441b4829b0dce0ff42479177127604241de8335021a186c77d938d1d722ab2247d07716ea1c945ca819701720f921fec24904361bfc01e804105320514084897f03220da414d82930dce17541fe8b0319da344c646805d04b624ec1e98109077a0434015861b271a123c51d8aad8cb601f4555caab01a2110c22a405d807a2c0c5fe84350d561abc02e8e69030626b21fec24904361bfc0208299028a0424086802b03220da414d86e70c364e341fe825b077a24ec1e9848f155a28ee2158901000e193c51d8cea955b00f432d807d155633ac687465b85a2196c22d4aab80fa33ac76347a188aa3d24687448f8dfe00f433e87a10856123c68747a187a61e842358901123a01f422f47a19a82157c22a43fd8c36086c124804105361bfc01e8299028a04344bf819106d20a2414986e716ea) (q (ReplayFast.packedGroup 6 0xa14560821481e734b439e83e707d20d2412a80d081b71b543688d2d0e7a10fc32e918319d60b048184061808234b439e86e701e60a2414980db027e04a41488cbd04ba01841e883d907ae0b1c0688893087642c422c84030b924df470d93d11dfd04fe06d80f30512010409f80fb04d504fe0208cc701b603cc1b4829b05260a24696873d027e2df46a48eb902760f641eb8d7f01a2224c22a84d509ae133c1038600827f0104079828901f504ee1f382c1071d036e07982890082036c0308cbd0692097414882991a5a1cf43738cc701924df4184854f123a3bfc4498475076642c40c6837881b70104079828901f60da414c829b05260a14696873d0dce0514084813b058e0f9c1f6871d078e08ac06d83bd07a6247466382d511263ae422a8441088604fc2548bfd128e008c5718159141504fe75c81950f41036e02080f3051203ec14d8299028a00ac09f80db00821cf4079813b058e0f9c69683ed1bde006414982891afe03ec14d871d17fa0f1c14c8145021a042401583691a92046c0a98435040217ec22885fd0ab2166442a886d1a4a200c8d789930935080622a844b0f1a403462485b71c5e1bdc9ca415381e60a1414d8041051203ec39e813b058e0f9c06d82931a5a0fb46f780191afe1c745fe8299028a0434084802b06d2352410085fb08a217f42ac8599201a06540a9420181b61bac079829b00820a2407d873d02760b1c1f383c7052634b41f68def003235fc38e8bfd05320514084802b06d2352422a844b0f1a403462485b7158208020a9cac102a5036e020873d01e604ec16383e707da34b46f7801905260a246bf80fb05361c741618299028a390c76386612672036a124d3631c5d036e31f8bfd078e0434084802b0dce0c4430d85a101b64e342cc86e90b6e09242c7894d126a25f41df8353075239746d4424999362fa464c8845192d062e650818b18b904ee079829b00820a2407d83690276331c14c814502120ef4172893b11263ae422f413b81e60a64020828901f6051408482930e7a0da409d83e707da35fc1159153040b0ce41684201840238a47914201937638ba0cac99300462ba20a9c6eb05360a4c72a849d137504ee079829900820a2407d814500560a6c1a4901502a6080409d819484030d2439e8f1d07d217ec51688c4832b00ac39e819504aa224c22f86010b5610aa0cac02b0e7a0fa444c86031bde3bdc39585ab1a821a120a9c041069234b439e818704aa0fa411c87c302a5061e0688893088611720a9c34900821cf41f488990c0637bc39585ab1a82413a09fccc7085504ee2d08b9481f716a460f81530a5503ce02086e706d63ce46ad86d70da21b541ac8f3d0192387403c82d306961b9c1b586d500821b5c1ac8d5b1e723cf436880c91c3a01e401089330e7a0d249ed80f31bde0f7444c87c30e5616ac23d8f150d1103ce1a4873d07d20954449845e81ab10d44a1899f134e25e44ca87cb130503266968cbd06961cf41488cbd04ba16b49be8fc3046208e410590ab093e181a02ec73f02fe2f8c63b82ef18e1010602e836d0da236441ad80410526369414c890d0daa1b5c7f082890dce03cc4bf80c91afe37bc77380d509c23bdc09d8ba7007a061c168807d01f6114468740fb81f64e141fc846d213903ee9e880fb07c204fc2d98d8f1a1d04fe9e892c7011639dc20884988277032402e8fe11b4a37bc020829306da0a6448682891afe035477b86d502760ffc344413b80ba0db40648fe11b4a37bc0208293053224341448d7f01aa3bdc1ad86d503b6330c344872307f22dd46c7930e81ab37bc36a843f2952460c35281db05820b0c1ed8df3017e0fe495440c980ba3694079897f06da1b446c8835b00820a4c14c890d0daa1b5c7f0829b0dce032409d80d507fe10ec09f418786920d3c16082c701a200c43f587e2827f040c34681f1205e0b1c3b740d581aa0f940f88ebd04b20a0423c846f014e022a06ac2c1202a0352064c05d1b4a03cc1b6804105260a6448686d51fc20a2406482e9027604fa06ac2c708b600c4209803d01aa25dc815413f8192076c805872303e20fa41a782c71ac214fa09dc6d50da210fc05540f380ba0db40208da505323d3a06cce950672422c2b040c9869240b2055c66321a60b041618d3521220f940ed83f91fca116202ec05d008202ac09480c907a243842a7825b05824d7a064c0ab027e04a402e87030236010414c829b05260a2414280c9049a00f406c81e11a7a04ec1e383d907ae35fc0ca824901e6169c0c840f3a6da00f458180f30d5250ba09dc24d02520da414982890276032c15b935e82770ba409d40d9808201740558129027e03241268703007a061c06c41958822240422a91b9087635e42534187853206a414982891afe0f5c1e387030532402c3958d3d032217540c38b031a25064623f8f070441061e43c91d7043d0366094837105260a2467c80d905d234d4065935e81b333840c387b10faa3b3465081fb1ea24b2c06c82c11451061e71b87bf1ba60e6c66782c3030d04ee0c886cd20161c046fe82c103e104b6379877081e73184079887c81930104144829900ba02ac094836903521b9c0f240b18c42330c6ab86a681570174020836905260a2437380b104d6352409d824d032a0f641eb8d7f01561cac39280c9072a1b3480540c98582) (ReplayFast.packedGroup 6 0xab21acc411005d0d5e3068fba86ab04e46d24353878e412a094cbed02510ac60d482b1005d0cb60d48d05005d0c9e03f82c88623183c32542ef89b2161214dcceb0cbd0a6626e8d7c815b02b425242938a82129213dc27b059d0a3630d92d28513141ca414281a18611c42c2426b8b6e096e34b8c40849b10348f090708477186c7fd8d350cbd086e0fd823a842b1164103d02f05a508069d68f0c83ff2fb42cc41a58eb640e20cac1c30b4e143423c859c83230dd4490418d8dae3fba0a9c621056100de01b8cd6828b030406186a6827f11744db82d2825311e4204412587fe10ec2c240fba92a0c32079c2d3065a0b3a06ac2c30cc503263468f2d200e1a02058c9b31c4e26c2057c4e90d1a351a055cb210b7a2c3a051c6dd23fd01de01585a308f2074a030d2550ebd01766c78454806300c403f805d1a5a098c4668757035e0d2411a806119ca061c6b44061806201743ab88cd069201fc13181af046a2abc7848893086501760188aaf00fe1b9c02e83571f824bd40d28d5b1fc200b4015862100c20f447e5922903ca0b9403b8479297a02bc051825f033e31ac09d843b0e4a1174819822081473f2c17283d124f6357c391872501a21a0426c822080ef01dc8ea81ae80c3017401881a50c4200ac01692f311622abc03f871b014601847fc84790e16187476090330442378c3958f0d0d0e2e2c7b54061806222c4030871b014601749798d5b034a18847f092f51f820d5c557807f0dce175405583c71cda0f541e9823d04be0c6c1ee891d077a10ec23a80af0b6a39dc33984db09ba26e45fe82850436196c374840b01622c0c7178735110620a42f78135078628fa058c9dd15e628c476e8c228147017401881a50c4200b47f08aaf00fe34dc1be80a308f203cc05883b30b3a167c3958f070d0102c6015802d01921cac0c840a380ba00c41ab81a5087a39ec3738621155e3f84016837d0db234dc030811b1ab60a1401592f325ea3f0445881cf077a0ee416a833501620f1c38d8bfd146a0f1c21e871b00fe26e49b99335067e137420586e90e262ff43a18d230d6e1a644a8884b1ef2487a030c71b00ba00c40d28621005600b4557807f014601847fc84790e1610fc30e845d206608846f1872b1e1a1a045c5868680c3028c38d805d1fc2046c6ad82850062069497992f51f820d5c4588aaf00fe05ec37385d5015639b41ea83d304be37e418d891d077a10ec23a80af00c22c0c6088bb507421e2a030c6eb00c102be20880ae80c30f1c2ea871b17fa16d473b867309b61374030935701a902ae1ab83b707720b947f68077035d028e02e8fe10062069401692f506ae2abc69b837d087a17a473d80ab01e610f4310847927da01fc1689373014600fc6a1859f29ee11fa079c357034a10f473d802d1a6e17a47f0843d0c4211e49f68aaf005a0df4015807f05a24dcc0518d432092088206ac7150ff2217441887fd0c62148c4f840ab80ba00c41ab81a5087a39ec0158fe11ab64bd47e08aaf039e0ef41dc8335015602c62089021015d02ae02e835700624bd40d2802b087a39ec0e783b9078e0ef416a8d370e3622c49798bfd1ab60a147e08a350062017497a8fc1155e0d5c0d2802b087a39ec0e783b9078e1b9c3108fe1005a0df436c86e91a6e1c6c45892f317fa046c6ad828500fe123c6b289c326e64cd426e840b214219b43378a4080c30184717942f0cde2782030c66f1da10176018805d1b4a049479c8289155e00bc030805d1e723ef4018807f016202ac018805d1e720184058943f267a01fc064872303e236ec1eb80d1087611d41bc84cd248d032631081db0d0e402c1ff83f91bee115a058c621267a01fc1a4834f058240543808da3215e03441bc843b099a1172030c03100ba36940928f3905120d546d38fbd155e01fc373870919ca3f64199816704a639cc6bf870f03ca1b4c058867526150176018807f00c201747fa40ab9a6a0b4202ec36d0da21b5c1b7898b00622abc503802d1f2e10f42ab825304be028c02e83e71afe37bc44d847f22dd01760188aaf140e188439183e101560172051caaf0692225c219406180622abc5038621005a01fc03082930192028c6dd80d507ce35fc6f781db1b1e407406dc3ff241503566dd807f06924054695825301a210ec23a924717120de2051c06101920da41498031155e281c03f86e70e461cec051828107f2101c32d870a814718841a782c1202a028c343843f07f207fc22c40c986d20a4c0188aaf140e00ac01686e71a6210f41be805d0e461cac34680c903e20fb46bf8def03220a32064caaf140e4054219902f098e13341bc405d852600c45578a070c4200b403f80a3050240841fc805d08ad028e015802d069240547454061806228441b58031155e281c016807f00c236ec169834927b6028c695825301a200c45578a0700fe11d41bc86a32101028e36886d7087a155c2ae8f1d208501861b586d10dae00c45578a070c4201fc373872302060ffc1fc845a80bb37dc020c2e9201500c6030898b008234b41b782990dce36947f0836d0192028c3688d911f5e0a2407d8bfd1e9e25fc486835b0dae0a1406d813f025210d407983c71afe12a406a8031058e01742c789930dee1a6482540f38e7a0f9c07982c70876139c22e4129850a1cf40ca8128827f11e471841298dd6)))) (q (q (ReplayFast.packedGroup 6 0x13862708969105a102ca3547e180ae3ce40f085530db621b43fc87870ada06640c98a6b1392491450b431f8aa6460402b81e11e720c7a39fcae90ff10c7e28e831f0dbd09ee13d865c8dbf14743fc4553a302015c0f08f3905ea154c61086de8153000c69680a88dbf29f4320c9670ae61fe22a9c0571e720bd42a9865d0cce09ea2a9c0571e720bd42a5c1e10db61fe443687410f0e20cc2a5895d12be127483889690c1a35122a5c5730332064c50a8a69248a271a29cc967150e15b43fc43698576512c9c5950685eb16a439e870916022de440e8e3b0826050c014810706d22c4c2e6864082970bd40238c7e80db0b4c7b1806c80af00c402b91810296307439e8dd50c86132c03f8f1f059e0b4c5bc87e08297015c8c08c1d04c6052c78f818780fe3e5c39f906880af061c4568057030e00c44bc8514839f285c1e189c880af061c4bc8057030e00c436d89510dd61fe40e7895d12b224dc4a2808d1e4a3c3c4b08be506ee14e471741878062015c39e854b19e2098c2a989731b760fa41e983d500fe061a2a9c54b0db6098c018908700fe0cfc6998eeb1a46530c26e8fcc8617231c185454ba302015c39e824506961a3c2a542458062494437582450a3a1d5c382895f12ba24dc4a2840d011a1b7c4ce8445180e137474d92090855152e7c68d2d07da077c18684b39bde231a18fc65d184209ee3ce865a80af1cf402b8d2d06961a3c5118ebb1ec636e202bd18109661b9402b831f04c6190c03f81af0402154c2a5827b01e51d761cc856d14990c7e01892510a2a1c340e7831f0e16145436d883f0e8221f4419849909c326848e4896889331b9464e882d0f82102c3ae938c863f00c428a92510b521cf436d8e3b160239ac2bb8b79103a173408d8225081616dc18f8e2d078e190447d834907ca08f438f8c2b0f1225044aa84991349073e36d83990332064c4e08a0f244a292202bc4b30b521cf4270896d02f6098c321807f035e08047758165160239ac0e780571942304c7858cb092db00c43fc85158c3a0e6473e44b3a30200c428a814b24a2199c3ab895f0e221b6c41f874110fa20cc4b491af0c1e444c24e84b306e625b23abc3990ae6292a28ac14b006246043758244829700c4131807f0295091692887f90c3a19741cc883b1491052e6998eeb035e052ca61801f048a080411b855108ae224c1a48515296d0916131807f035e34cc39e8603048a181427390491cae1d5a47ac02b004223d23d0c73d0f420faa03bc50100ed278600e8e20937b1a2c4de41db8c42076a032c50300c9241e37a890690ef15ac43b47758dea1dd2198c3311c9d1b7e36f8e849387159c6b7482b80623bb2033c04900cd143e392882a8243143c09049bd819e2a823cac6f50f2926ee0618bda83fb07f403140178826005a182c0ed060926e62d18cdb193926de113890a936724dc1e0895a8f3321744318799135b2714a0e8a5893571a5c155499f9436284c35d8a149333102c261498b8d1e077c15694150136262c48e8a430daa06a40df8c0c86b70b8c4f6804d06b600740108c7f132e1b549008c0c932f02dc521847a92f31b944bc49939eaa17724c5c2e30af20eeca1884d319a126261e390f092ff29ec4bf896493071a5ca18497f8ae620ea4bec4611f1525ee12181f292f31a3c445497783be298a4bac8951122379c4b2495794e6103453f4951a2e60fc4a2a494f931227a42c78ada929b006c1fe4947984220fa4a1c73d245d24f64978e0e829f053c2ae493b8e1205b4285930a926b172423b884092471a5c491493389fe14ba488c2b3178d23fe12b83ec918b052c0d8489d92e61fe244cc2c5035d223612a943c8fd714042d187ea811716c400e813d011521166f088448b5b09742d690a8909f13fc38481672615211612e90be90331b6c375904a8fd727bc1fe47e387a20b9c7d3838e8fab08dc48547cb9e0606ba3e1c25719c91efe1e88fcb05ce2eaa3d8c25128791e8612a8c808f170c4c3ec83ec8ee31b8c345937c8ebf109420a89d68eb71714a0a85a7141a175c1a382dd06191d4e50983bf14b103fe07f8a1a8e87023450d473f9dd6530a396ca190786272a37cc89f13911bbe4e3941d14b5086618e80e30432373a376c73d0c0a0f9411c85de8d3719742b7867b8c16273233ac96f07323dba333c61d0ae6197650a83c3138d196e2fe89c48c3b25141e189368c170f0c50d45fd8786284a2fdd03503d24f6c1f245ef88e20b342d280b70b0a1364066888685af0b8c16b404d93da013415645e98e0a2ea20bcc1b1035a08a40bc45d388e20b342c28145099a2f322dac095013633ac196459f8e7a1cb22c7c56b24fd163661383ab05d2033c867458b817e4bf22aec6ef0ea5153e48084ae8a7f0c5c077845689c30fc48b9860a89b711ac068430980960c2226bc55f0ccd133e16a84611e0112a643288292961129e36d884e893f1b4c340449d881a51aa24dc49b156a1be4562449b8df61bf458744999b5607cc046897a82930524a58448f8e0a111474e447f85c63dc2236c5b317da11b47bd9385271e07ec77e906c88671b7476c44078082033c5db440385660adc02043ff961a2bec4938b1e874321b43e78803106a18bc35e860f0a422bf21b7c6cf22d10db62118c7e86d71a0c342862108f50da6017837d020e156a1adc9ed0092) (q (ReplayFast.packedGroup 6 0xc2e375883b215a0c2c53d8863117e137c3cb4481952e1aec53f4245925a20bc41a8d2510c642b47828191832246ba027c02300ae0a144ef8d550146102c35e860f009e20b41228481105a0a54143834b111e14ac47d8ebd102248da240c057050a3554205882d0146183c35e860d0db621b440d8a55152e2a441cc8fad052a0a1c84c89691512223c297846125ed09162058057050a1b6c748824511f617544088c15011a120469d8a18848b1bac36d8a97143e2a447d6830124e22a2419f83c71d7a4a62027c6751d5241a44544023809e008c1228979115a1452122c057048a1a3c39e8d2d06963e3491083ed159a2754259424580ae2eec77c89470489008e39e8057050a008a027c057050a277c6aa80a30816103430789510b522c042998677009e141478f814292a329fc3ab895f128f41a478f464d8cf619342b481ce9283291c5288a0f13563e72100c2630c8601fc10042fd8cde0bf2241cacd1b761c943aa42fd80ae0a144e08399126e0bf445689cd1232274426f807f126a120c4e449358dca13fc073949d0e0a09dc3b2802e923324b441a883110c60fcc85642fd80ae0bf44e6826300fe245e7cb89139dd645b247dd0691811239e23082d50d0d238e1598dae86630cc458048cd95ce42b2454c7ab0d7615a453b47ab9de229ea1abc4ff216a0d5c2954521881a14823ccc69713b11b7e34b86808943186c5d64493938e0f0452d44838b7a15a46bb43f390fa212c249928a86b716dc9494319948e0f044e0430d90f615d44d942fd938e1aec4e24057a3020bf401880570dde308202bc30d0e26015a0bcc9670aea2a5202bc30d03c2015c8c082fd02f200c460e8031152a517c3c08e7f150d04fe03f844515723a1c634813f22950c3617e803123020c34610834b139e0f044bb430da30200c417e8a7100ae460417e830d06b60d2c3fc908706310d6e18686eb00ae460417e80310db6251c72a884b0632421c19f8bb315290c660188e6f0e1e4942186c6eb00ae460417e817900621b6c18c82eb1caa215441f8d2510960fcc1ad8fad061a246448b86df16150c6602b918105fa00c436d894710960fcc18c8a9a87e700c454a435b952a15d44d7831989be4a2a17ec3f30e260bf2186c07f09fe1d9418c834b0592244c68f80a5061a1c8c6dd4319972e4a6c18c8a2285fb0bf41a5805707e605e41ad908700624aac27f87050e1e111433c854d18123a7c64e872b1ac612848d1435b87e605e417e87990aea0d2c018835b210e25721adc3f302f20bf43cc857500620d2c37587ab115201fc26f848313a20f041ad8a64915325a426f86991af616dc2dd89b912c51eae3cc85690aea00c41a582eb0db6215441f8d2510961eac03f84df0556120c34b8a8913b2288c27f87550eca1c946dd80a48a7f14fc51147ab8062224444a86df12d11e6601880570f320d6c43d47998062239c471834b05d61b6c42a883f1a4a212c36f8a970f32421c4b2479980620e643b48a508dbf1a6494591af2392474425342fd80ae0fcc0bc86e500620bf44b9867b0cb615d42b484df0c3a073c03f84ff293a1d94843833f1766212469286df1df20c7c63482b501ce17a236fc6990af6321c205882d0e59120e34c848285fb00c436d82fd0aea15a436f895d14d6421c19f8d23094e137434c8a0514e51b7e17e80570db620fc42586df17660cfc84346df8aea00c495584df05564a2c34b828d12d10bf601880570db61c7c3d5886d0f0e29bc09a8a1b011a12a44b2807f210e0cfc69184a705fa137434b869905aa2a5c18f861b056a11743448d531ff912a60cc819303e50fce33790ad10ba12a40bc80310db60fcc32d835b13590fce85688651052216c69288630e9221743f786eb095205e401880570db61934175834b03be288c43d8799011252c48c28bb309be36dc3508f8b091a038c2dd834307e611943f487ae8c9b42b44328829006219ec26f9185201e16dc2de81cf0cf23be2254c66f0ff105e602b9181095205e432686ef0e2600c461086de8ddf0d2c03646df80621b6c54a8a7128be4c6c3c0823d030e2a1a326c1790062015c8c08ec902f212a401891810ff23844610427b85760c7a0bcc66f00ae12a413d8e11006201fc8c086db0d3620fc4259087067e474c691869909ba3aa4502831f1d82117c00e94c3057605e213dc6eb00621fe4185943704f512a632681e10062015c8c086df152a3b244b38a71139e090c25490ac8dbf00c402b864d03c21bbc36f87e1806209ec0f086eb16aa0c2a377c03100ae19340f087f90dbf1bac7b78a010aea25fa326c0312302307401880570c9a14541a586752302494437581df0615193602b86750ff10c2e36d871510ba1bbc92489ac80af0c2c02b853984c61cf493d807f035e233474a831f80fe0b3a185c05703c23ce439e9181063e0d2c7c68d2d07da1da41e383d107ae0f6418585390c9a2a6c54389670ada475a326c9790aa71b6c36f851d0df242b442e87fd0dde04144d6453989ce1cf47c6834b0b9a110430085590e563a5445491a289c3302c4d1431f863e154c02b81e11e721cf427089730c3a073c696835d07a248a493d83b705ca509c635893502621cb2270d18100ae3ce40f085530a720c7c4a883710db61f844a2839b12ba24dc3dd808d1a2237ac43e84e10c7e0aec5fc864d17e5) (ReplayFast.packedGroup 6 0xd0c6758584863f34d4809831e8433086453043438b6611c40de859a8433296c65a8a5e81c708e41ed8335067a3fea047d37b1239002e3f79249230a3e3c5d982ab2962234c262821880034614a588bb31f1e0aac2dd85c101c60c741a18dcf0f5e000400587e9011e11947c543ad90ca20a4431874910ba1fbc7c78de68037070c2d383ad071a006a2ecc99f289e50b4454899f0ea6513c3ce8a5a8b5b1e5c4eb453b8b62070c29d813d186231fa28ad2ab1d3e25a2253c8651052218c3a4885d0fde46145d985b705ee25f4420449394f63f6c5374105950a29ec0828a6e88ff4f4c0b8832b86ca0ee218cc3b906ca4c22124c5ad108a0752011c66f004500d62dd86eb0ade362c27b90ad1b8221e4230885d0d2e0dcc5c28680804700c423f80350656008c12483191e26176495543198ff2124c2ec851484930cac23f8319073200d401186dd094e3c4c40882490df215a443d42498e1a09241e48a611f5a2972253c7f9136625cc7898719102236243cc8dc08633008c01a832b094e0c642ecc1570e321b5c3508d888633008c01a847f063229447d68f131499129e23f803500461b7452884a70aea15a47898970894f1fe42ec8493063111fe011803501471b942d7873d1db500d6018832b0046028c01a85fd0eae19347b7807f03221a6c1a582e303be076c14a88fd181a11fc8ea81ac832300c40c887ab0ade3eb453b41918dba20fc43e8031094e0cfc8438285032235547d18ea8894f00c42538d230d3213745028ea88c9b00d444385fd865600d405180230d1a00c4856885d10b6205469284930ff21cb433d865d09ee120c36a88ae89271a341a582e303be076c7f882951a422e3423583c728861a1201ac0a300461a342d586751f1217f401881470926008c3f28535006a2cfa2fec73d1c01124e01187f91f421452051c03106561b74335864d0eae17f40518f6f115238441e482851c4e3aa43a3887b0ade124a3a3c6eb1c5e20642db87471021028e2fe803106322a8c4b78e11050a028c6aa860f081641a45d045fd80620cac36e8973110e17f44549063172522a6530856f14b5221e0188f048c9b0cac33580230d1a00c4856864d10ba216c41888151a4a221c1cc87f910f626cc70882850c5a183435e848323cd221e37583191ca91de60da90408cd700c419580230dba19ac4b9864d0eae1de47d0895b126e418c4b14779806219343ab80231f422562335c73d0b561a341a58f891f1a34b41f686c7003337bc00c88c71ff51936856885d0ba725cca16432b8656240c011432b80460cac01885a50dba1a342388ebf09660484335839905fa3dbc34d883f10fa19342db859718821b4c28394590ba636c4675464d8dd61cc48e48697000e3aa217ec1210b4a11c475f868d0dd642b472a885d10ca19ec32e8fe710520bf420582cd0ba619346be466b80460cac09080310dba3c142ecc031215a21744e09089141d12ce2d284711d7e1a342cf86751a5a1b1c2e98ceb05990cae01184b30cd60c2c01184b306560e64335834b006217647b78e110ec20a148b18ea88bb311c401885a50dd609ac72a83c710f626cc1f285d9047a1de4443432b804622a4238830b00620c6401185a5065522a60188319115112ce01888fb1232008c2388dcd004611c44b985a50dd61b742fe87f90e3e20fc3e6892322aa0fcc52d8ea90966516a491c7ab14c2261c7384919806225cc01185a508e23734195c7f912de2a8c1958e7100fe3d740d648fb806225cc01188a98ff222a448187e4915316942e391e28fcb3e8428e426b9b8609ac43c47478d2e1d1a3cbc2e717191d8630d868d0b4a04842878471047e2cbc00380b505c200bc4f08ceb12023862350c2e71ee119d634a85ab1f121b2c363830c8cd716ac34a8f890d8e1cf4697847103a63bec23485ef059a02d401489e11c8e3834675464d89d633aa2fec9731382271c84689cc8acb30b46ba450f813e107c85344b38d2e001a241cc8712464262090c471016e15e43698120861b0b8c7ca8a431fe22472185c4710d1a1404789841b10823bec11987e485fb1b4c31086230ec2048420f8baa8047189401141878b7a4612011c0310045013e4f5941d158d008e3378023009e061c524839912ba29bc02b807f05fa15bc2b48a69126a29aa17eca490de2271402b828513ce1c542fe83c110ba1a3c143834b14b220c416882e3117e27543189003159a03bc881418794e629bc02b82851231013e337804f004629241cc895d14921bc44e28cf10bfa098c4568a691caa15940c38a6a809f008c5248057050a29cc335892d105e34940c840238cde0bf402b8023009e0f0c18584b30c9a1a3c011804f07820f0c259830b00ae0a54143834b111e120c30d86750a1e15a4186875500fe1c9449a8dbb113e0b8c566430d8dca4aac1868f31005617a2287ca510732143a33ac61b07860f043758285215a2174431885b10ca20c43f787491a4a20a4318894108160e6447d850f1f1e4614a5882ab176636dc2de85c10d4223646ee450f8c3621ec4b288bf1486143c3aa448380ae0a1c14a834b111e1a3c52a8a6507320b8c24189688c9b3be428a864d00fe24d2259c057050a24b441a8863215a20bc692883107e60644528430b933e015c142824509021a3c18588a90eae1c142228f6f19d2491c0c3825f09e1))) (q (ReplayFast.packedGroup 6 0x3e7c1cc895f0d76257200cc02309de008c00884c10046095c00880191de601fc7cb8eeb035e046c0978165006a169c5068cdd1e0a267c0c883bf115206540e190871ae200ba01ac1a91de61c440118f05133e06441df88a901c629bc53d8a8d0926103427b887d0a4209344008835006a183c31883c71d520a142d68509027d00d671a91af0069038e2b78a6914f2137c2dd8d7b171e00d634b92d31d51006601182570dba038c00c83e507d20cfc1a4834f0e46175c85688630e921adc8e9869909ba281401a4019802200640118257078e0f4c1ea81770b4e065487981c3046a04bc01788fd05ce454a0bbc0e30022008c12b86dd215a370c42d81770d2e349419f83ed0e4646bc146803482ef2174431885b0e92349499d8f9f0926505c5d98a6c81c7004400c802304ae1bac38a80e307ca0fa419f834f0e461c947998235025e06a405385ad041606ec0c68cdd0d2e4022071c0110032008c12b83c707aa1be42d390f3038604bc4a64019a15a176442e40118022028c00c40c79fda06aa00cc0110032031c78992aa818f006495986eb0022008c2d9871510ca20a4071823d04a209647d9817708ca32fc0634177a56a293a071c0190dd61c5443187490022008c3f280e3120605dc1e383e50b5a0cfca48914c82ef4acc6e1887923ae1a5c40885bb229a293c47e839910c225a2071c01100460064375871510c61d2442e88150d1a038c1f2833f0692474c35b869709ba375c230846b08e23c4c20d8cdd102217543f2868d0b6612bc0bb82090a6206cc9e981b909e6330c2c48d3511ca293a0bbcd950435038e1e3887904d63c4c4084019802249e40114011804613bc01185b30022095c12c82510032119425180c68033008c00882570cd6094412c90ad10c61d24071868d047a1b7400c81770a6a07f401a81fb8c361a820bbc66b0baa204469381768033008c00882570cd6094412c90ad10c61d24071885d10621a3411e86dd00320f840fd840b0c56444c30680350c9a33ac969817683f71a34335823d00461b740fd85db02ee14d40fe80350563186c67592d283fb42b443187491072217441886eb0c1e24b4889928b23ae1a6432586491eca384c42c41778cd642b4432882902ee204467b8dc119da323435683770be229420fdc68d019e11ac1938dd6803309643468d8100320f9a071c68d04a20cfc1f18cdd23a636042fe401180461a34008840b0b661b74071866b215a2174418862b22261834154803503fa07ec1f28319069e06ec35042a9a15a218c3a4826b059a0f1c34b879083fb42b442e88310c561af4306885b1a4a20543fe802304324f9ca2784831fce28ba071c0230b66038c0fe8235837e048c10441fd81c607f41f283d507a6008c028801103521a342088675005e1a84173900a83fb0d241a78f9701c6008c0288011024606a436f81fd1de6104449885ad05ce0f54675870083fb038c0118051024606a436f801127b210442d6418d90c61d248e940e38046038c028807f1f2e048c0d482b1016a34d413982ce81c7008c02880110d1a01fc7cb812301c60f9419f8349046a3bcc0d7816505523372071c0511f2e048c0d4868d1bde038c24b8687148a0c7a071c5b3227e082c09193d08023008c2d986dd01c61bac335871510c61d240c681fb00220f9418c833f069e06ec8e9869709b507ee335868d0b660f1c1ea8dc304d6475c34b80350c361a847fd81fd1b09063601185b30d1a038c375866b0e2a218c3a4818d07ca0cfc0fd82090d6e1374252914f067e1bac38a88630e924ea48e941fb867e1bac34680230b661b74335871510c61d248e986b70d2e1a6426e8d7d095e4c1c01a80290c364f6c7fd418d81c6008c2d983c71bde06340fd42e990560b2a0fdc1530d1a1b743358dc304d6475c34b900d0c3600d20c6c33505d2391c99040e3804616cc02880e3031a44fc1048097037e06ec0d486a10dbe0c9c9bf418d81c6008c02885b30d1a048c0d486df064e0d0c2d6846f095a07ec1dc812503190d0e01185b307a60f5406880970a9d0c9e346846b099a5342071cf970046014434681230352038c1f2833f27ba08d4779807f27f210fa11ad0ad10c61d248e98697063e330a01aca55152229fc01a8a9681c7008c028868d024637bc6e480e31de601fc83481af1dee08d445b8cc281c7008c09181a91bde37240718343078e1a346e18697198634d419a90131e6a0c9c1e380230b660f7c7d58d3f0ab61be64088878887f01fc1a48cdd12021be2140c68d0501049621f81248fcb04f499341d58d1a16cc0ea8901291e228a10fd199043d1eae2d98cb708361eaa3d7c6e5201a1b4c36a91f3039a04ac60147ab8b661eac104467580fa19d23d5d3f722791e761a588fe8f3304249f9479784b209441a5909505ba034423584e300dd1d1e72390948df3110422b46dfa29a3fec173802e8d4333ac26d4051825e4c9a008c6230c4200444eb86a100a244fa350c6230c421b5434685b3076e004433f84ac8d3711c48da4675812e0d3c8db466b9ede15cc2ba8a7a89b71a347fd868105ca136a326c68d0bb638f4a3f45fd88d61b7a251c5b308e20b3482d81c31d7e128a232c6d30d1a11c443a8efb03ee4f4c853912b089a3bf2063c68d08e20b3405a80c919d631e45c5801f0b0a031c2cd90c921350d0e3468471059a) (q (ReplayFast.packedGroup 6 0xf641eb8d2d01a201ec3838ce880f7002c1a58cbd00f625e40a38d2d0e7a3e341ec83d701a20f4432680c500ae0b2c18985ab1a5e11a4276846b070e0e0404f81d11cc204641ac40c580160d2c65e807b03c225e40a3873d1f1a0f641eb83d1078e19346968285052a065459f80c503ca05920cace27085d05962d5855280170d2c00540459e26015a00bc5b1267a005c0ca400b80161da4a538045057605942228261101e01f4a50889b194d0596005807b294e153c1ec807d0689026627f86e52742156c5d6400b8696002a027c2e10319002e027809918b201ec17581e10c9a002c347831301360a0a04cc34b009e015c34a8313013e01ec21f83c107c5013e027807b0132006414a828702c902660f0807b009e0bac0058295050e0a0a027c34b00f6013c34a8389028e0f8c031943d07ca0fb4a4683d107ae1c941c286a701a202647f8914d165a4e8433f8fb0870b0a5486181d1070a2cb4482850b16dd0e1623384111ee5018e34a8295050e3ffc6b086a700c63e3475e8721070a026407c84af09560fe4622816d17e90e166b08fff0e1217dc75a839317ea0e3c21e838480c735847ff869507b2099c4538ff101f203c4168914d070e0e04596850b0232263c03143e380f6136a1c4c04f052a0a1c4478718809f1a3c03d82eb03c2013c005c00b0a6a1492027c07b052a0a1c0f0888f009e1c241c483e507da0f1c39283e3105e20d46928863215a1c4423185b70e690f8e3728295050a18b42fe860d0a7903f6372807d1da64a6407e816d089a4e821c4c29507c60a54143830f16aa3ffc384888f0dca118c2fb88a11ac608b403e845f0b4637342f2867f17e1013e14a8287111e01ec14281e1071250f41f68725255642b442e886510be20c441485fd028604241fe8811009d0f8e07580a487130a54143888f032e35847ff86e5071203442fc807d0edd0e2605f83d90452089c43484f1071e501c2cc82c30b0a2edc2a0407b99e201ea1a2c70707ae03443478ce880f70d2ca5a807a83cf1ff436e81e70e8101ee1a5943f00fe421c1a2828707c601ec3848167253604146d88bd70b1101ee1a59087050e0f8c142807f05a20d14a1f848109261e7412b90f101421c847e3838907023574091807a89271bac25184ac89030d2c843828707c6124c24090f087c701fc0998d5307be0f8a326c2b31c45192e02a82828c931c1c15d832f267a2cb413d4345856e0d141684631980a393c26a884f22de08b49cc82c319c904ce93c81328117026c04545fd850a0a1c14a89990c61087e2ea821f197516265a580d08ab7050c426446da7a211b4017454f85761c1c1f2944b2716532a297c6e50a0208fc3ef886f19b114960188525215a21742908fe703fa255a292c0310cd5041603f87c2801700c4386803d215a2194414885b1a4a218c3a4885d0ffa0414005849714e512061e3803103c23bcc8eb848114e50f060fc8535078107e61a5869503f10f0601881e10cd61fe40f081fd00620f02290c1fd14fd07e6696873d0b5613a47c683ed0c022b641eb85cd03f114561eb80d088d311a406844db8dd60784386803d0e2a2194414885b1a4a21743fe87f903ce07845aa849710f5079e54b8a8914fe27442de81e7124d12b60f0871510ba20c4496942d078327441e08b5514c9128e0188ef283f307e44538d4e892f4b9c0fe41e581a22ebc2e6844108c6476c36b81e4892700c40f0849319e21cf47c683d10aa5124e02b828503c2125c5aa803109261f8224bc0311de6277a249c87b13ba15a444f405581360a5403c8423027a0152232c02906be0acc9e442839bca246a099c07f251e23bc21184130da61b5c2828915165a0acc14182c91e9a408c099443f8e322f0c0ab404f90621b74496874116aa013c8c2887a87c7015c14a8287069650fc427838b87c20e2c447875487170d2c3728ebd0a4a14a40d688890716057c0e643e1852a0a1c1a583e10e561c9475e8dbb07da2b34463888f0a5e1884092905887c3223c29543df8b5e106c0ab852b00ca049c36986d71b122cb448841338266332a1a1c68d24d60d0c2d643ad8d1a11bc20894d086871a3420b846f29a10c7e05085b31f8e1e6410543198b66027465442ef99d60032126c68d1a9e1a04796809718f1091613982a284370bbc34041b988de00ba0cac287052a1ecc59641918d361b4c2514011806200420c6c5a722be0882071c46f0822188497c40c789d636b2008c66f002100d6050868d0696468c84a82dd0032106c7ad885308de3d4a00cc0a10d1a468c2d987972009004601180111c16008c06392b3003200d42d880e282cb019448a4019804600443cb8018818f008c12b81650266365c0638a0282cb0594008802304ae0bac1a583e5078e1bac0c68ef300fe3e5c7088eeb035e04bc1428b2d050e4f34122843d1d52479430d8a050b6e4b4c26e86971af5063601181d7215a370c43c91d710ba218c43286970d3e1fbc3a48829031a20ec0008a7a831b29bc53985bd0c364b4c5354177875a1c520b2c011004604fe12b80198b660284105834b0e8e1db2008c02309de008c0088019006a16c495980e3827e15d4955851501c64a6434c84df0816061209fc0352566008c0eb90ad10c621943a4882901c6137c4ba9185201e0e642db85bd14aa19e452640e392ba0e645244035a566) (ReplayFast.packedGroup 6 0x14743dd84f70a961f442d584e90fce180456c82650b6e17340688e2d00e21d4418a821d079d07f609880450176016428e81678b4213bc39e87090b8e1e342838d070c0a144c3388f5d1d6a0adc3f84131808a016400581e102ce087c09885350ff21974396897303fa2334913842e8263078485687f9039e1cb44b9835d0261087e05d8167008a002c0f087f912e612cc3f0416781761cf400581e104ba32f4148877f24f60d241e383d901a202bc12484ed02cd02be2e488931c95011602c80bb001613bc3128045083610fc0ab8049015d011602285a900ae3b5c151802908ca050c1b741f789de16a42808c9d176209a20b3c71710f102ee01880bb00b219ac00581e102ce0af485687f910b625cc6929227092e3be20b3c00b03c2087c0b38a8d215a1fe407f835d244e04c40fe8a9682cf02ec10f800b00b2059c0f090ad10ba1ff443288290ff209841df827924520f440d9885b1a4a2054418922703ee14d42909041092e2a42130ca1504c2286213cca5b14be098682f8219831e3eca0b3c1e112be258c0b390ad09ee16ec10c421f801607849ac87f901fe0784856885b1a4a02ec02c800b043e267c24b8a1f08e2186c6a28194843f42b4432882910ba1fe41df8a5b0d763f9c3a9840b04f208f414c85f282cf25144ad83bf0ff102ee0b3805900161b7405d821f0e224aac130867b139a259443687871e2612a43a18a6e84c3078436e85750c3a258c2dd87411e264a4c41980570d2e0a14130892d12d1087e05d816700b2002c0f08217057a087c50c89b50dd616ec1218d74857b19ec3fc421f8176078400590ad0ff2216c4b983c31a4a489c24b89d0842f18743fc40bb817601642d892ab09fe38ec2958bb10256104c5c340bb83ae059c02c800b03c2087c15e90ad10b621946928829128a286c45a88b31432321c7d98f290b761fe434b8247042e21e419480bb092e0f1450f83a30e0e08ea15ec21f057a0f447e5922903760d0c1728900857b01640b381e1215a2194414885b1a4a217400583710ff2513c07f895b14be232c4678c871f663ca42dd8247042e21e41948f688537054c250421f82ce002c0f0821f215a21944148a1b14320a6c509421f8b62059c37281e1057a489c1ae83d1245206fc856885d10621fe40fb870909fe499c0e6860d027a498431541f780b2078440885d525963704a03800f0d2e1a0439183e9027607dc10f82f918290af60b381e1001642b43fc886501fe0efc3a9882914be0a6e2dd918482cf14042d18bb1193a0164005862502ce09a63e0802905460af2127c2bb2471059e4818167193a01640058dd902c64aaa0f3d2fb12ca46144ae41678616016400581e10c4a059c02b828517aa496c37482a30052050c6608c7e82cf168c00581e126b242b442e88310ff203fc0b390d7082610e41ab4167a15a21944148167142e061c5094167894e1d4a0b1c12b027a1c249ac85010b461b945068b870352337423c8e71020607d477a41298bba10ec0944075978200ba02cc03100ea016445682630e7a093c0b185ab07da015c16381e682c7098c39e86051f36132c0b181670666339467e815a849f01d402c88ad04c61cf42d086051f3617242e58cdd296e0f5c2768cfd0427015c0f3c9131a65058e13186ed0bbe368c0b188988233159443c405980ea016408c81e71de61c240b383331b624a6c5cb807f04a64c2c49d80d117ae530c220824f00ad079e77981ab8e12059c19982691b62174484141358e0e0aec14d411980b201d400581e1215a04643fc89730cba19ec396835d09724abc9a2411983c2002c08c84b9113904660f090ad10ca20a442e883110be002c44e922703ce24b414282fd00ad016603a800b0c4a0464109805907a248a48ea81af071e0acc1618da100ad0166312800b023201d40d582130baa1c440bd86dd06e225cc408839b00fe21544368e2d25261eec0d788130f0e016409a8a8514c2302c5464059865215a45418a5d11b227240da8fbf07962e7c25f8f7f00b203740f742138c4a084c15442bd9206015a154cc9d024e14042d18bb1105a1fac6e68da3056624ba0d7d1d5035e0c6c0d641ab8c4a002c08c807503c242b442e81ab1022174c3fc8dc1244e1a6477c41ab8c4a002c03a81aa848b496c12241ab8356084e7e5890305ce015c92d82a28357078444e411f82ce2ae45f782bd0f6901d627789f904ae047c779870902ce059419987c3035636c403a815b02460df41ec802f08e64c2a08fc10503c242b442e88150ffa095c4fc817b0016047c1098a151022267c50c85b30b0508661ae91ce842717540f090ad10ba20543fe86eb04ae05ec1b8944f073620443dd8dc110f21f4419483c7079e40fc1088217043a1c946ba8c9504322a3453d82132689047e0f087f9215a216c403885d0dd6075c005837126b203fc13c8a151fce103c1cd8a170f7a27dc2de876709fa047a13cc7f901fe42b442d8d2510ba513c24b85d914ca186c15441d189d216ac34684a5015e11840448d3b1efa07ca022c81d20c2050c01482a300890656383861b08ca03220b2c35f11c504667898d9706aa1c24198805717aa18c2062c68d08e235f427185850da63bec43a82331df9027e37285010a5e027c90887df10dd027e37285010a5e09e41ae8fb880f733ac7fd400b80621a3c005873d1f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed40fe832d0dca0ba2081c5b10dca0d2c1a783dd02064fdc9e88109065a4a8a0b9c5b1027a30c45c8410386960d3c1ee90ab1e35009e0238173004e09443f280cb019a1b943d8834b02061a9c8a685ad0d1a07d469a84030d9a1eba0fac9fd0e31040e15d922713fa0a6a013c1731e2605cc081868d006200d420d802703120e3ca0391f3024a16b420141c188d65342081c6e50e0e0aec30d944b13fa4e2c01291f302062e1a0b9c0470b6204a40b68173019603343d88dd106961c8c0e081bb245107063538dd7080a11ec196802d0056409a0b9c047068607c41f281c100aa009c1c782b30505009e2d88173004e141429641c18b6204a40e09229259607d40c4852c838307040b18351a80e100a1a1ccdd068648a49658189280e0cb418d85ac868733741a581c10566058c0c4940706362454196c13d08462e4218dc47508264c420b1c5b1045e05cc013850502c507062d8838f13fa08bc0138163a5ca2e42094c7070576489ca25938b045e04a405f82510f62082c1c68f188253186c0b9805903e20f9412c8ceb09ae3daa02cc61b069e33746758448808f011c1ec83d70a021b942d886dd0c4a20fc42a887d0f8a04a402c8709141a175c1a28ef70efe1c8c0b1875b187a496c0e0832c82c716c40b18e3a80b30f641eb93590b62016418d81c103520d441a1868f20160b840c68f0706590d0e18d85b107b201640e081a907ae0d6423b847901a200bc159834286b316c41ec80591082086c39183ed03ea32721a1c0310efe01f4391834286a30f641e385010dca0d2c1ee8cdd08ee21042db8f070d1217ec0fec6e90e6904a61ec83c726b21c1c15d861b281a0d4438785b1006201641ac81b30d2e2a641d49295159d011e2808625025211c48f99391008e07f2094c1290f620d2c6ec41298b6205b42d8831500b20e3ca03831b038204a2023c5010b621b9438382bb06621f7ca25938b141a337402381f107ca16d412c8eb505ba3ac21b4c2bb247224e4a2540af8e7a02ba1b0c2590ce90d6615d93690da6247c1abd2cb07f90cc615d870728960da44fe92cb0b310c86018833085031a34061846b09ca2f32126c68d0e7a32f46e88d8106923374276846b049a392a057ccbd1ba20d240578cdc83fb0a0419081fc86ab107c04e90a6868b0d7c1598277206a2efa092c68d024a11bc2044129856600bc0c6841302510d0e805824505910c6e09e836c8207186c223846f0635011e19987230b8a186c91382bb0e0e1b94018810317aa058c23c82c918fe011c25043338efe0f9c1eb85d6866313bc17a428185020c8677d81c103510c6e20b8408862b4b2c3ea807483db07b461f42fd8dea170c94942f98dba3ea20b6c4ff25322ec42098bf502da2e1a178c065122a109c09e853285270aec383801d00f2108c9e482cf0dae4962127c361020e093a010c0210526098c01882bd89de01fc48b8538856f19a454f41ed83da20da149c02100620a4c3818279020a0adc5aa92290366002c8b58a8b153e274c34c8e5126b22a4a15bc70300fe00c4005829906962a0454c819f1516299c483898914490aa65128a66853328841df8a6685270084082827900621c0c149410580fe00c4199810525362e5c129825f035624ec06894c3088247a445084568527002c54c86dd15163ea454f427980fe0aeca538da3069e04d2028c25700a10996307843284c31b7424e8a74843b1a6482a41ed9006147a0cfca9918a22a020b2c4df14e9027e36e87cf106a30fc54f4021915a008203ac5a300b1008601089f900ea0f7c3c982610d1e01fc209812507c214fa03ac02113f2002c03a868d0b5e049c09b80310dba027c789807f0e32106c76982930d9e1b5c15984e309d60e446d18514813f1a3409381370e061b9491381ed043a027c21a8153015a2c0c42a89050942118469288131c9a13cc2c083c727462c5203ac9f9004204dc381800b0f26049c132807f02ca09e458181af24520a6403a82d10566100c395875480eb01fc0d792290f26049c09b87030dca01d43958403033e0f743e542998a06149c774419f80fe06bc9148793024e04dc38189fd071e067c03a81318e4a0fa203ac43500fe00c4769852b005a102c03a8285202a04c213ccd53055200b43df42658f2627fa0d8d4a706920f746648443294100860ab89f900420d2c347807f253606c40d6825f1d760994134c295071509961a58a2305921f641c38ebd0a65008638189f9001601fc64e81af036248a4129825f07e210d409a8c9d00fe06b40af929b006218945818265050a008415181a9005a09cc098840b0a660e7c17841318dba1f3c41a862f0d7204c48359292804301fc01080531dd1099609a8c9d1b7e06a403a853321aa1cac1cf85850d021f6c266845680eb104c03a41358c3604d20b2c1651c9e10f401740fba06a03ea130c127026e21bc59689051791087e1438bc8843b04dc37284170a4e2414435824e815b16bc056902883fb21d416680b51df6371c1198c7883db0594727844710dd039e073886e8263157c6a0924681771b743e78835125a2a7a02cc50107f9011636e946b153d002e01881310016011402c80bb09de199c36e81fd043a06640c98573142a271c53c886d06421e1c52d927703d9087605d813109de011402c81fd0016199c39e86dd06e20e6c49b896312be) (q (ReplayFast.packedGroup 6 0x2a6402d83c7006a29d426f8055153e0adc096405b80160dc41ce87bb0fba00c4381800f153201141a58b5505521ec401083e5047a096409a8035153e0adc53a860f0de61a6426f8149055606146bd853711bd015634e8134808b003c38180210062002c8b5829906ba0f44914922703662a644e98a21153e0adc0df935903761a641cb8a93054a1644490802590924c4a007c00f0e7a009412e877f1ba249ec81e824d015e0922012c703001600840078031008a046c56b90610b5200940188ad7023601dc5fb40458e060154022800b00622a04010870f00b101160058031001e1c0c02a8021150201640b382b70dba21b43c380451526102c54f84f704c207444e9405992d6274c4e18a8a80ab003c01085a906420094010800f06421c0c018800b0dba1d0441f8833107a21f454f82b7125a1a648d7936d06820c42007c0550e12003c01080310016016c02c85070b4e17145068cdd06661c8439d834500c24d6401880191df6054c1aa8fb680c31c3c0304059801e0154381800b004200c436e886d10521c3c02c8063132a2bc457b818f03263eca031ca9f0cd21b744368829008a146454c896b04322a4a02cc00f0e06002c018802100b1016e02a800f0042002c31280990e0602ac036805b07b20f5c1a58b550a0e00c40a3870908e2430c77d80d11eba306c7a28369072a018c058406d81562d542838709013e016e387834b00622b5c02d828500d902ae283870901560d741e88fcb24520b941c981c9020628340688cdd1abe03c407c83e70e4242cc33f85970aa21172055c5070e1202ac2d2847110ea027c0e980d7060502ae018870f0dba2a6454f866902ca087204fcefb10ea3d741198c1b07250266007802100161c0c0188ad700b1016e36e80bb074251d42068d6680b32a0436e8a9910da200c549914720b9015602c805b0042003c2d38099013e1c1c15d861b0662197c1ec805519d5027e381800b0062018204cc021001e1c0c02d805926b2002c018801908e2065406280778816027a030d129013d016e0058021001e1c0c0188ad7028e00f402d8c3300c232444fd4061932a2bdc12189f480b700846b08fff001e1c0c01e8031028e002c56b8b3d032e315402d87070576186c99e8783120a01e4a5381b107ba512a02dc6a70cca02aa02cc00f00421c0c01e803100161b7402c85d51606016c6578061013201dc1ec8dd10e4a04a204cc6dd107e21f404f91c922c9018692985b310da200c405881b00c2265457681830dea150a030c58300c2063c4d3405b80b2094411e8703007a2c0c36e807700b50166381803d0062011e0a38ad70baa2c0c62a400f8e06003a013c7070b5e00c4232841b05263b4c12784c2804b4cf438384650526223c017824f0a59003e010800b004e011c2d7868d120600941e89229244e475400794070d02106c2c284cd0949009601283d90b5e016420d834b287a08a40c4852a80b720fc83d887d23922c8202cc05907b21a342d780310836016c20186d30a55016e065805b13fa0e3c020853102d20c1a02cc3d9057607d2012c903004a0f1c02c8f130dba38ac581815a80b3186c38382bb281a1b5c38c4025804a240c7898b0301f9009634685af0dca00c438382bb0c36512c012805901320f942138fff1ac2099c45380f9095d02c61e3868d1dee375c7a28285058602c2023c0270042011c0a580cd07b20534914922723aa089ca03800f24f61c8c2c2414d829a0f6406680cb00621a9c0b1868f06963af4a1e82290312501c3408bb708f608942984163819a032c35383d90062058c391872b07d208a40c4838f280e0acc69a900d11ea1a220b1c6a71bae11ec0168621008105361ec86e50e0e0aec30d944b13fa0e440b787df0a9e0d2c9ed9183267a157c25086870e560a4a0a5c047004e008400586dd029a0d741e8922923aa052ca038fd7001e0e4c41f8b030d021ba443e8fde829b011c005816302da053427f87090dca07541a5893b26160e0c1c381cd052a01e416441d589fe1c2437281e912764c2c1c18f03039a18845d8807908461cac1cf86851dee45c4a31416d8e1e05320b1c00b0042009c023814d020605b20add36d0e690536581807701f9040e39281031d7903f601886dd107e21f48e48a9e80ef04d402ac07d069e529a023c0270042015402381c92451011e1ec80470b4601dc0b683d9019a112c18a8075287a056c9814075832e26da02ac6250042009c02385010b461b9401886dd00aa0f441eb80750e1228341a28cdd01a221b43a087f5106605343478e77253212646e68bb108163594230848b01f90536018862517aa01f4169407580ea053464e40b196f602c202ac021004e168c005816d0c4a011c2d1803100aa0d747e592291f2a072c17382452596052c769940700f2108c0b18477237208520b1c21b1081015602385a300621b7403a8741029a20cc0a580550dde0adc2fe414b8e4607c4081ce9707d1015618a8351071d011e28086e50e0e0aec913861b0fbe01dc250925b059e1b940a540278042002c023802700aa0f441eb83d90dca16c43468e770f56106c09581d480ab002c01086e500aa1c2427f8345043d0156023802707a20f641e38b03020601541598163043f0cb41414163911e04f42118c1680ab1b7441f887d02c6015414181fd86be087a0b1c62502c6) (ReplayFast.packedGroup 6 0x6018800080ef224c4f2404787ba009a01ec6930c320a3c31d40279cce2b3200cc5bb1b3a417200bc9031aa6140400f827701f5002e0138fb28003011c0008e0b002e0004023873d0696223469683e707ae322407e800b00ae0a1c14a81e48017011c0fc80168003011c6448017020a00f40058a95003229c402381e1002e0bac0fe8b550e1e01dc8cf81d70002192c4c8400189be1bac38a8d7710ba218c43285bf000101de3fc814b1d5500063f787491052000200cc0470696005c03b8f13003101de00586eb152a0784789870f14fa42f44c8874b215a13cc42e885b10ca1ff469288290a4634e405d403d802e382407e40279b36417200bc047004e385c00b4027802e011c6788703007a009c00b80470c92002c03b8b0d160a2b6c5858af320fd01de0058a95001601fc03b8af30ac62bea03bc00b013e2a7457c81e100ed00f600b8047026600f2057c3c7285d00f60138017008e01fc1a582d300fe0a1c1344027802e011c6788047002e00f4013409f953a1a640f09288804f005c02383df0c921c0c1a5800b150e002c0138af31539009e37a800b004e2a7203bc4f5029a16f40a740278016078438a885b1a4a1a545aa80270bde09ac36986cd013d00f62d980a10d2a0d2c12b90f100a2468c7e3820b07a20a1c091846c804f3b4405880d6802f011c64480170e3a011c005834b197a25e485e80af1539005e0238c89004e011c0058703069600d454a801700ee39bc01e8b0c802f0d2c3d88707267a529c3b4854f08ca2cb403e83d7002e3ae45554077801604a40f08d65161a2c8c26f8076825304a411e83e5078e04d46798a86826b480c5718b0d1646137c2de928c825304d45718b230d32052208cc31f221100f62b587031361009e02380270e0600f414b86ee807b002c54e800b03c239bc54390ad10ca20a454a8187129d009e023800b004e1c0c01e8745217a02bc58f8b0d141626c47f583fe815f002c0f08a8713ee29f2013c0470696002c3a28703004e02bc0f08e6f215a216c4328d2510520c2c73788110176035e8e48b1c815f2c7c5868a0b13622c8c2c7890925cd01662d48df5111e10642954047808e02bc02c88ad04c613bc7d0807f042502be023873d01ae046412e8dd10efe02bc93d82488233011c0af816700b2035c0b2804702be058c2d081190e7a015c09d828b03c218543458fd5080604a4229844f1f4a16dc28e814718ae340c6678925085d0596023805901ae057c31c816380ae3a440f0800b18421bac0fb8a7d028e42f40018e550ae6254a0afc05901ae011c0af8e0900b2035c02b804702be0a2c39e813b0232185434584071fa9057e02b8e910e7a07840058c210ff2057c17a8a7d028e42f42b989530005057e36d800b150e04ec4c0856d09c224fa06bc04702be02bc5d1815f008e059c0058c2100b22a1c0b18a7d217a2ba427a80d70e6e273a0b1c05902be07dc023415f9746057c02c804709de002c0f08c210c81057e5d18059008e002c53e84ef0016057c1908a8682bf002c610873d03c214d439f815b89d216ac6218ad90502177a06bcc911335016602c8e09008e016439c80d6825b47640964059808e03f431c805904c60af202cc6390ee2016208cc6e30231054e74882d280b31cf4381918100b204ee91483d1259604ea02cc059150104b6274879f0d2210744f18d46820725ac4e98ad7011a25ea023c1531c1204b40a9804707ee1c0c08181e10db62a5c0ad88550ff2349401e8421239220b4408415b81fe182c0ad89cc82a704b40058a94829b1bac2de89f7220e35d2096c12d1c1205320a5c6db02950536023812d07ee07840a98a17029a073c1df8a5d02b748a470a8fca82a71bac0f085690b7a21e46e08d75078e1a5c11e8fd52302309c1f28425082a0b043f19014829b1bac36d87f9107e45541f98aeb0c2e37a20a5c7f9107e0fca096c047025a0414387800b143a1bac0f086db02f22a6c34c871523ae370442e83c70b7642245478e55139e4384744412d808e0784005812d04f204d65438c35153504b602381e1001639bc375871510b621946928829150e4b9c2de88671536461434b8707244e08ec53840478e06011c0058e09153904165cb810504a606ac42741298082100c9ee82d082331c1c87782bb0c261e0a023c0fd0e06011c081c1030e0e09ec99e82bb065e381a081c07f1faa460430a868b084a10541458e0702be040c91487bf037e06ba081c4031bfe0102023c29f0dc63f548c086150d16109420a841d05160a9c02381030e0e0aec4064047807a48a43df81bf008d040e201840700822fb406583d706923af41ab838e81fb1c0c06bc00b1539027e1e3809e818b185480540bb8176273c25d8a8e8177268c4d78fb3185a2ef2058ced10231012e0259242815713dc9258e691a76102c3cd40998c2a0b3203bc5bd00db17ac48491c880c70644549405589ea1bd42de805480b30aa402c4061a21201bc205846125d1016e2308d3a80ab01540c78183210a249a02ac4f50bda2f9c412817f265101166e2901e804318840df81a9165a026c156400f8cd224b434c8e27124220bc41883251a4a212c8e486b10d66170485b400b801e00c400580210e7a1c0c022834b1f1a32f41e882a8808b45ac14c83d10522274a010c0450696003c010803100162d5438182a90f62))) (q (ReplayFast.packedGroup 6 0x54c51082f305ee32e49bc8c0e82a7137c30d8f9d0d1e299c73b83c919e904b606780770732137c54e823d0086045c08e81490d2e47bc122941d14ce20fc45f8162823b01dc1cc80cf008600042b5819315163a7c7538679181214a47ff88a118a5045e54080bb249244d2089c63f00ee0e640188699022646bc43f8881107a1d2408e812d022e2a72096c6990df6458c18882850a921aca08bc031022d0476018863f0d32044c8d7817f022f220c414887d0ffa01dc1cc80cf008618547ea949f0816108453a8a81017652c40c785228207058c081411380ee0e640188001078e0ddc1ba83c914ce044c0bf811d27a60eec1dc8365022d047603b8399006204740678b410c2a32248c08fd5293e2884145840b0ebe29d46948244823b000468f83b706ca0d8c15382bf069207c2089c07706ea0ddc1e38001022623546498d1f06762c1c1db4113a7a60eec1dc8d1f0daa0d9466981710cfa03343398584819f01dc021871b019e0e640188a98819f00c44b24077808601dc000803114a101de38d8077019e02be01880a4815333ac45f40a5800200449284077806201dc5d1871b0152000452b86eb0aea460426f82970516283c0898ea1078609143458fd5054e1d7c05280ae8227000452b857509be403c52a86db27ca400483e8fd5149a063c12185b70b76102c2108705088a10c41228e9d154902a60008a48814b16dc2dd915f149d01f62058fd480ef0004018895880871c74001803112d600c42778001004606c437181d3000613bc00080230362015c49b895d052e18744a282850e7a1b6c09d8159067e0b541f383c710321a5c613402b95ae38ca001c0430e7200c427782450002000c0118399036218e403e8147023a1d5c0548c570cda092c52a400380861ce40188d2d0e7a13bc122811300fa04b400185b70b9a171c66e8a9307ce0f1c48e82a914ce06d44c24003808601f40968d2d0e7a000400184e708a233748ed855907ce4f4c0b88ecb116e1e34015900c800713bc01880430e721cf40008577028e2b5c03e812d00ee01e469682450c0216ac53a80a5000602345108f8d06963d6460c88c7088211542ac8eb902e101de39e83ed069201dc66e412d8e7a09542e7860307d21144746411380861ce4067c0010062295a054cd2d0e7a000416283ed07ce095419c80d1088217342ac811328e501f6696873d015201f40688cdd040a0f9a054c73d04aa3f8c0c0407d819e05b2021c031008501a6481815a808701a4277871d0e7a000403e8a8b02a2010c510903d19aa25e45408ad7028e159c612404380d21c7454584ef048a010c5408cc50ffe46c4322404389de16a405484e9008610fa054c2eb00fa01a438e8a8b02a213bc122800114ea02340548c3b025a00040cc819b1e1e2dc45ee82c507ba2f7a054c71d00fa01a427782451516054453a808d07860bac00080a902a612a4787878916621c7a0a9c4ef05d602a453a808d000204b67878be281533d8c0a9407d80d21c740008a5680d301a4277871d048a0004011839900fa00c45298147023a00e48c091d9141e29247488c0080fb00c41cc84ef0002008c31c8a5280d313bc0008069006201f40118a53015218e452540a9806201a4000807d149a2954277875d0e3a0914662880310ca477203ec71d000200c452b80698e3a00041cc849b09de09140188a8b02a201f45408ad7028e13d466285671b0e1fec40285b7100e1ddc2a2842d00d200c401d873d09de062c510812d14ea0234054418b8062000481e8a3d19aa05fc614412d951613d4274812d08b22a7420581ec80d300c41cc82450e7a01a40ce823d207a28846fd8003011a29d42d591b280fb00c41cc871d1516054401d84ef048a000437285a90c723c3c54e817f0c1e323c5cc81a5032601f403c82551852050c109821502122f94205818b03c6338a122c245073200c44e94245800200c44e0411d823a292a11dc1b1153908a630a80b7051e0a84a4c8479005d089e16d83d30775089634886e326fa0642058c4f70161068e27b84bc82ff517c0bf411383463b1466a811323c9088604d830e843f08ac8d2421ba7a65134980859884332f2c2c6419f9de6067a10ac1470286043429542139ec6243c6fd404f8d1e0c4c772809b009d02ce90c80b30c2a02d41738429044107f69ee8acc83b73e5417194310af2076c1dd84d30bfe0ed20fcc68f05c650c42bc84d303ef05142ff8acc83eb1a5448083191ec107a6480806e83cb1a4c17180c48017090c00541d58dee0f2493841d38b561a447c441d1923a16b201dc031153d00ce019803b170506c60009250835716f471c8866832f132c6b541958af6259a0c4c9670cd225a20c2c5670ac625920bfc2b7153901ae00f806a82df05bc1a4825700fe4eb444b40dd81ba3b3a0b7c16f02f31354923416f80fe095c9d68cdc82db224c220845c82d3096406841678436165a0b2c13d111d058e8b589d282bf1a6437b8d25103e46bc1ba8310829f08e445b414d8c2a462c17189bf11fa0c32026c6930c2a3b5417184b705ae02d4026400b8ae2002a09dc937128a0c044ae413584ea164a099c72304d904a60008010820b2c0c0088ed081fb24741dc40fb9e0226f480940d7888a1c142a640bb92d62a642b88a808163217442d88151a4a120a00ec029003a0a8a04fc5b12959) (q (ReplayFast.packedGroup 6 0x1bdc1e383d5123a49c4177803b02fe458c1798494804f00040188a5714ce0f2400c829902f6288436e86f7004e00ec0318a75006a2a64938886d15261ea471787750f0e33ec2db8a8b091e040a031c0010062295c00c8a2114ce0a64013803b0c360f2436e86f7006a2a649388a93209a0b3201ac17b0005009e1e4869922c619a48d7815f10fa21243e386b305da0e9a00cc17b000600c46448a9d0002295c00c803502f63224031801906960f946b08fff03e2009c7f88eb50015018e0188c89153a006403183c7048a2a648f7834b0002295c37b868f1dca3ac4142808922c600ec30d94570d0e1a5c351846128b61ccc533887d123a1fbc7f88f8b14e9018e0188c89153a000452b803585aa0b8c53382a9074e1f143d440198696000400c8259012a3bd41f28bd90416391c187401980622a646448a9d006a006415b405f80020f94128847e806b05ec6448032803300c40bd868f19120d2c000800b006a29d426f80190e4a018c74f82b1023a1eb200cc17b1912002c000903d1e8e047466a400b80be00c403b83990066033c021800b151601d40a8856b0b7a299c43883c91106316c6378829150213e48c28a93120629d2005c0770dee017c0188399006647bc089803b019e0004096801909ba137c354800b14ea299c1e4945b2096091408c82988033010c03b839900620004089803b025a02ec54086f7019e01e45bd811b00322a4c0a380010b8a123c2e885b719ba4ab4a174079888a1c149a68079022e03ac2db9296801701dc1cc8113007600c40198043019e017c03a84450e0a4d3426e84df0d5e29d400586750d1a0c64075828d05620eb444d945c801700c4000812d150211141228ad7028e090c0058b7b185e2cec5498079204a252c63240758dee0e6454581510ad616f403a86a90e624d9444184f910522a4c6d980d3048901d61cc8a8b0b7a15ac37b807501a62a4c27c90ea81a743cc2d381c302360e3410588771502415c2808db509a2037c05c87f707ca408c1dd407587322a2c2de8151048a090c6c38c5f18c62a0481989030ba9017e01880770732044c06788f7008608f407880f51516054437e856b0b7a17c44128821101234946c185430a8e219c6cf8871152613d427d8329078e0f345338a8100be14ec03a80d304cd03d603b839900620004089803b153a00cc09680f1047a47bc07a811c825b1114382917b1e610476067803100ee0e6453a823d153a47bc089803b00862a0405d91290be64c6c41188310fde1ff442191370a36148c2308a9309e62b5c28b8259102e46d41428f3f053103d603b86f70732111438280cf00863c4c54080bb0be6208c41087fd1a4a03d41b9811d09e615842db81170e61047636186270a3503d6a1787730e6616dc12d8a9281e300c403b83990066044c01d80cf0086137c3548a7501e23c4c05d823d00621bdc16c8a930a0e2ae2078c077073200c40678a8b0ad603c402a8a8081e3033c03b839900622a2c2b5815109be29d401986a90d5e137454e841b01e218a4633845f058e31da078cc75190a2dcc2de8c82806700c403b8399022600ec067800101ea29d401980f1023a2a2c66a81510ad6323a08ec5af00023a7a078c03100ee0e6407a8a75006616bc089803b00023a7c03b8399006229d4000841b034a3654980913c80c736549808e58806700c403b839901ea29d454e8043000202ec03184dd0066047407881a51b2a2e02078c03100ee0e6433a85b3022600ec0678705088a045c9a680e30d1a0ac418c85c50dee00bc54990e302d60b648378183168500ce018807707322a7407a8a7500c6137402181130076000409685350e0a11149a6803325ae01e407882671a9608b407540f184a20ac2075c4450e0a158489d89490da6419a019c25901e203ac56b81470056312c5c180331ee9018e0218077073200c405d81130076033c0008063047a17cc41387490d62045c096c0bb1516335499641178d2e0a32031c04300ee0e6401880bb022600ec067811d00c6045c19f8fe8823b01dc1cc80cf048a2b5c0a38c3680c70e6401880bb022e0cfc1a586b71442212ca278a670b76018a08bc3e5078e1bdc2bf87730d2e2f1454940f580ee0e640188a9d022600ec06788f70086137c08e80f5150202ec08b92490482091c0c1818f0f6e208c4258bd1230a1adc15586b90d7e184419f84c5063a35b41f283c706fd03d601880770732044c01d811d019e137c23e8a9d0086000407a8cad025a32cc265902f09e22f6474f8dc681eb01dc1cc803101ea20c406784df022600ec00081830332090c12285b1025a3a7c8c28fe915162094413833f0dfa43ac3dc88090e920f942a386bd0d8213ec15583c70c5a31b41bf412d806216dc33c85bd151503d637280cf00ee0e6401884df08fa044c01d88f711e6010c411884b212e1adc155833f063a1a5c1f28ef5078e03d412081990486461479482450b6e377417586f70b7a1dcc5458a930c361c1427f84870bf61a0a07accad0be62e946fb80f5032e15ac33c8a8a823b033c03b839909be2a74021823d022e0474a588823047a01dc1cc80cf09be010c54e8117023a52c4412880908fa04b412c85b102a613c426384cb1bb621045458d831525054e06784df00ee0e6454e823d0086045c08e94b1104e1d2435b81490d2e1b9423e91ef107e) (ReplayFast.packedGroup 6 0x329445a40b3810e020c42e88151f0a22ec3f78f8f1116230204cc6e310b6349442e87ef013222e47c7859f1181026630a810b0132169405a8697066e404c11292cf01650496018810b0022217440a87ef0f4a020c0438081010a23b43d186e323020a1417f83c3077e22ac467937d00a63e2c46881911f7e2382047ca430d1e0b8c047410b8e3600c447b408b8da61414280850301be265c045802e809f169c0278e05031904262d9868d29a212bc04e81b8800700040018ea70cf2005c79284ff01ae3274798812d02d6176c6b08e9f00d71c9481e400380620174211840b002e000413e8153002200ec001806b1c76050c0858109181a0aa4615406b800609f40008153002200ec02e8421006247bc2118413081616a42d1815b050a01ac017812502a1056e392872b00060174789834b0f1501ae02e85290b4616a4395800304fa00040a980110076108401891ef0826102c78984ff050a0d2c035815185520542035c2e3132e0714566806b01860daa001c01700ba13fc9ae812b08260d2c596800282a701742108017006209f411d41339cca0c4a035c6cd1c7a155c0a28441068e2b3202ed29906963f4486b80170e4a00046048b01006201ac0998ff2802f005c789882d00ba037e016815280bb005c49980171fa24a643c980df087a1c945808f1300b9054e347862302a5005e00b815b1b2e3c4c00087250d1e40f43ec822b07ba011c4ea82dd07b5056e0ad8131002f104c27f87651c76049c0d4802f0d1e104c6cb8f130dca0b844ec8687027611dc00b870503ed056e347841309fe1d946cb8f130dca1f648298e3b1e5e049c758831304e600ba0a9c2e1027505461328ac3163e2c640ea8ad282771a0c5bf868680070b2c00182d282673af410f8bd8814b080c5ec400380620b0c05280310e36000c01940a5a3020292092c27504e648046b8411d8a023a3a088c1112381046620881248227057c3d441038cde00ea069c0d31f59031630a8c9f018a05140fe40ff8ad2477207dc56b21d503d612993f881e303ec8c040eb87924b0a06fc503063503662d882f0801b1a8c006407782f601dc1cc871b000501260248d1681a715a43c040cf9c3e4b5205dc71b153200040088a951912014a04fc3c70113076c0fc40798ffa20540d1405380a61c6c54c405380f2014c7ea407982522a52029c40b14361b6c345861500a6273420e8a6f23020a1403e405380a61074537405388fa027c0448c2717961a5c8c080530dd61b6c145807906b60632044c09f08c246041428a1b14de102c36d82d504e601e438f886d05f61f343fa848500021ab45288089074e018a04fd1810c2a1a2c78086810516401c34b80898dd61b6c03c83530ebd01f60ac88e702b901e607f867b00021a2c30a8fd5054e497c0138415019e01fc4988123144d01d69bd872b18790136114804c80d3106c78984e90cee01a409985011b9637e47e240638062298202fc41b1fa900d6018803380661c6c4b5805f053e259a019c03312ba00d44b3805f12d61c740314035806a010c4af89650e36451a01ac0350e3a00d46c98074806b00cc4ae8b9d12d64604142803503c219b47ea868b12d2102c644925f128a01e449b813b0d5e428203cc68b054e322421284150c2a1b8c019937d00ea1114125870520de17a428582c1271a045406c8ebd25c900d64b586eb00661c544318749191200d410b403388fa00cc03c8d9308fa00ce4b5805f0066259a03cc71d00eb01e403e805f00ea25aa03ecba312cd01e64af8961030a25944ae81e710461ff498f910100fa259a03ac62512be2e744b28d9312c24bec37a818509ea1bfc381896903122564307869925ce4d9443e887f10ae20f41bd831080c7259426f862512be10340ca86ff12d1017e31280a480ab10545d4403592ba075c44a889110ca20a402189651bce4aac04f866a80672e8c4ae4027a7aa18da012c3d507d500663718554802b24741db400b85b607d2001c03102f600640058a9d0006033c00a8a75004a0a64345811300764dbc85291b1150202ec2058431031e4c6a012c03100162a74345803100162a740bd8113007609bc30980cf00061b8c9b790a524be2a0405d841500aa17a4545401582f64764089803a801700c401a8a99002a29d40bd80270c4a0064000803300160adc9e980250d2e0a34684832b02e9009600084df14ae1bdc0128d2510ce1cc454585b70b761dec5494025800228843f688490f521ad40b1833f05ee017c2468d090816435c8944015811200c401a8a99004e05ec00c8a210dba00545498191048a058c12190890e3e208c3c4858f00f22a2a00ac17b0112018c1a78031006a2a6401380010032288452b857d0b7601d46b18025048a1dfc6c28259012e06cc9e981bf07ca005472f81b724fa0ec44308a8a811300d40bd8031003216cc2d785a5048a058c54080bb17c22a4a031c031006a2a64013817b0032288436e8063048a058c12190890e3e208c3c4858f151601d45498079920611c47388ad7135101d60188a99000205ec00c8a210dba4224411858f151616ec25d80251d3e02ea031ca991442064454985bb00c6009430d86a1037609441dd83b904120e3410582e70dae0d944eb9307082e0492012c6dd0c4a000452b86f7007605fc34c916302be009494940638b761b74312800114ae)))) (q (q (ReplayFast.packedGroup 6 0x3f5405740b181620042043c273027501ce974913708c21fec1d58d251cb50106321823720f1009e008807300121a2c30a80410d0646047ea841504e6009c0438bab202a1a0423b87250e7a0f9405a93891256229405940b58d16185434191811faa10541398027175640541f288eb03fe06345ca810f016a3ffc03f81ac816b1a2c30a86832302322480940879faa4604345861500821a0c13988eb004e1a0423b8725066a02f4809873d010e07fc0008e46810f08e405a8086817b00247ea841523021a2c30a80410d0609cc3408477066a1c94013812d11fa3d5406883d11e3622941d240b59be21772020c7250c2a1a2c013804124be2fb4a44816680833f5420a86150d16009c92f91f1175601049ee833b016705441684087810e08e46e490a301a10136090804c80e7004439286150d16009c7ea9181082a000492f91f1054e02f403992d90cc252a4a0d8f6b0572404c23b80b480e7002430a868b23023f540138e03293e1054000925f23e20a9c05e8bed0e4a1a8c05986d920ce194403980cd205e52ca066c031074a0b44675807f1bb2071c10d8147281d02ce30a868b23023f5401384150002497c8f882a7017a00c439288fd022a04d405981ff17de1854a4f868b08ba00242fa9032817b2fb42218445089e02f432a80a5010902f60048bed283602f419188fd1a6902f6a0d872505a22f3c80a80b5a43200242cf8992814b002436c8277121a23f41b381351bd901ce004859e80231c6c05a803100e601dc01982570002004454780f123020a743458ba3054e033411a80bd20460292078cc890c2a4604a4f80f11faa0a2c10c40e1a63e23c443940cd8c2a1a2c780813b07f23f5205cc4e3038102d60188a9281531a5c34c80a880e70004018871b00e62a4a048c2011baa2c0426e878e80e702446448072812300c438d87d700e600c47ea91810d16185420e8415050a04ec16a89cb143205645364073804600c4547406980d2055a01bc62300520b9c1b18153016a4802004c151006e0b4400480370e42033413880011fe500260398b2b006e02e446d80e100e62d943568b6d0cb22d6c22c863f00ee39d43a6874f0fba1d64761885116c20fbc004946f01222ce2070c073006e2d4a039c0370e420ae40398085088636ec808948c80e702e401b8073164a2d4422c8b4d096a038431f80771d4a39d41f7800907ea1d3c5a7875928de2ccc048c0370dc61b9437382b505a628dca6382eb08fa0242039c63f017200dc37186e50dce03cc46d86ab0d5e2d9c32c8b5708b20ad41698a3700ee0bac039874d0e9e1f743ac8ec316ba0fe4a3794c7108e2cd2079c0b90d5e2c9a06ec669020502e605c80cd806e0b4a05cc721006e0fb41f3822b01f202e400080cd04e20ce415f924109920342066c03705a102e601b87210ca500de01b80848093132c0bc403f960604a47684037869e0d2c1a4807f02be1ca439380011e3e01240668037007e05bc44b84d509a22f3422c8eb3017100fe0af800100fe0d3c78f8049006e00fa05cc6e30dce28dc079403f80023c7c36386c50d961b2401f81051b7a46e42639246807f1b8437186e702fe2da201bc0cd02be1ca436386c50d9218fc221866324820b0401f84d90446165c0828b2916b22d245b1803716bd01261a7834b069205ec0af87290e421b2466e821104a60fa405c8f350462069c2cc8105168e2ca45a280dd1e16075c0248b36820b1b8c370810482bf02141a4834f00fe51b4068948127f1057616e93dd1d61056e2b880618b76018202ac6e3004e015431a415386c630e2038c5b900e232440ec907a82a301fc042414d9dd6231205fc20b1c8a083a027c259017e1a3c1a380950266013a0a1ce0700fe3baa096d2191279035634580bb00ee00cc09680d51df2095c03f8eeb054d035603b8033000218543458a1f0db621b440188291faa460492f840b050a0a7c03f841d114a29fc53982d1237a492ca58807d01aa046c548823d21be2742096c29f1d5104962dd8b8e8217502c43786190c6a28e431b40d5861203b470d863c80731c148348445269a28da007c039001d03165bd81a7006902ce36a86d101a902a6a0d803a81334b34222898d18d1023673c8d98810f3bdc19e81e51bdd00961ea81bb004a08241058ead19560eea042c0770069020e171861b0152023c9c040798c3602d2030c07900c2208c7da408194ea274c0468a2080971a3423583270d0100e600080390062232201cc10b0732000400880b30072020c04380310f4623840199181052e0a9c03f804b1faa0a7c2058d8d11ad012e01c810b010602043898eeb04ae012c0d78bea807300e40858001002200c404c808711da1e8c371859f017602140f591810c260a2c14e86350816031446e91d9053e23447ee88d6818b1e8c30986350dc610542f440858216477407f856f11ba3ddc46b403982160004008803111da23244678081010a03143e487cd0f4e22147cc81eb0072460445a8285077e0bfa04cc0010216004404c80b2818b020c0428f86816700c447640998216004404c82eb1f06216c692803101661a5c46480eb119e3b5401c82e3029a0312059c09910ba1f1c0188083010a23245e98f87119d02660858011024a230c7c191810dc6217440a8083010e026445e8f85117602cc45c812d0e7a3efc460412d8b5e) (q (ReplayFast.packedGroup 6 0x1fbc34782e312f202cc03280911f0a3cec04981b30b6e12241dd84dd008e180a05ac1210035024e7c291c503c602ec705805280bf219c39880990b6e16ec05e405b80f601360758045800201ca00dc01b055a1a3c03a8f6303be03b418b82e3008a290c9ee80d10392481c05a83ba808b0cfc026800905c61a3c36a861b1f2a00ec06e83c7060a11dc34286970089006e171807500b6496c00d86d51f0206a200dc07500b6496c28082e31f3a02dc521801b08f2348475888fd028a03bc7b1805f08b9016e079868f009a0b8c7ce80b708f2531c00d8acd1d62024c0a280ef1ec623f402d865508b103ce17186d50c420ef40e58b2c80370b8c521801a81e33dac01d40c58ac64f9205acf350189002600480b481530024054408180120202015c009005500ee004803a81cf002414c40d98012058a06ac0090551034e00491288197002456b40c1801249b2058c00911e502960048ab481470024567409f80122c2204cc009151502460048a7480fb002456e407b8012299a039c00914ad01960048a8080b30024564405780122882029c00913a500ce00489da804f457c00840238a02004200ec5ab0145004e347862313b20b840ae801280370d341a3891d03920eea00cc61b019a019200bc61b0182032c16e807a801300c403b80330012005c67880ba802f002464480190012008c0eb812914e2137c00b8a870ad21e540699291078e260c8cf40178032075c011805700120a540008077006601fc00b80030299002600c81d70046015c03b8033000204a436d800914e22874610801d107e212c00d80bb1a52034c013840b150e41a454d401b83ae098c048916d1f2d0026011801903ae015c03b803300020024029826300fe0a7478f8f570299002600c81d70046015c14e828b00ee006c019807f00b2178406a80990c260a1437886db053e1a2c7ea82a7081601f4039801117da00240528a6b1a52285a004c009157102662f086130032075c011805700ee00cc386807f053a0a7c0cf814d0132281407a92d305722e2202cc0190036008c0eb805700ee00cc378866d00b21c5407f856f029619740e7807f0516039c7e940598032008c0eb88630e92009e336869902960aac32d40239746009c00d807700663e8405d80150de200640eb81290db6008c50e8c210ade42248aa8e6301e6517a013c01b00ee00cc7d080bb002a1bc400c81d702521b6c64480230ade009ca2f87611dde03cc0088a871cc6077441f4027803601dc0198fa1017600540948c89004615bc34a86f10032075c38a80270ec2186c058402782522a6c3be91d7013e298a00dc1290002294c000808500fe460414e828b191200640eb86db004e3f545d1840b141e02ec6948a488033000400c801b1381009e13180590299006e00c8077000204a40138a52803301dc09486f10066006412b84ef017603644fc84df01e223a4011856f201e2a6c0bb80f3285e398c1e383c90ffa205409883e514c6160c0b7801b002103ce2db85bb0b7a00443bd8a8681e301dc013c0270065036603b803309de27e437880bb01b21c4c03b8033000204a403f802714e2008ca2f85b31dde2a1c07b85bd0236191c73140d9817601dc01982570de20004094802714e2008c09f85b30ade287438a8e5510ba3adc3fe8815032232d40084027800201fc12b918119121a2c14e82a702464eac51340198252273c6449181053a0a2c03b8033053e3f5430a89c70816105447580d900a615bc0398011004e2fb400c40a589ea241c2de910106ee187c2ae40198252273c0008c8900ee00cc8c080d900a615bc14e807f0286029411e86d10032046c0d68161139244046cd8fce803315bc09489cf1f22148c4e48803003221945cd40d984c6050a005c1bb037e028434a90950266002a032c50f00c9033617082ae818f165c008408b92160042043c5b1002a022c06f8bb1050500b62d880151dae0a0c0168623010d01f653489c700fa285204cc0331d5202647794023806229f200bc26304ae008c0638017002a015c4588c210072517c54a814b1535031e018825700462a54018825704a6097c011823d14a61bc453e856f05622a6ca2f8d750d3216dc2dd8149002212c453840bd890e004205cc8b1010901d60e185a705c60eec03a89bb123902d60188a9c81671a5401ec5ab007900260048110815f002425040ad80120732051c0091db50276004933680d30024632406780124df2032c00917e1017e004864e80b700242ca403f801205f201ec0091f1100de00486d8802b1c6c042868d007e055c09c80a3120600dc36d841b026e00f40568461002a25cc2d7852b09e6004478988111a7500fe00a8157027200dc05189030022000405d89d314ce10dc52b403d9b42028c7898903083600f40ab81390b5e14ac36984f3006e005417089d91e5a1a5c230803f23de004402d82a91a75016e00885811036220c886403788364a3c0424015806e017c20d868d018e213402d85af083614c436b868d018e0c6404e932709c6083463582e50029017e01b80d9027a106c34680c7005a016e05c81d0806f240c20d805b02ae01a433b806502020b7c282803700cd016e346805f12063c4c0578b03006247bc02d8084806f00dc0a0405b8b5e106c481801102ae04dc6d0852b05be13cc0b1805b015902be20d80371b42) (ReplayFast.packedGroup 6 0x12009c6970d32118407840058062009c03280bb002616ec2d98005036606ec820881b1106472401d836103f5009e0238026802700c403284f7017616ec04884df000201cc37b801300da46143c2803b1042118430d8d250d021a5c02f4013801600c405d809109be01940cf914700fe095ca348eeb025e06a41538009024a00ec96682b50c3600c405d8065033e451c9698705088a41a403f92470d4601548178bbb05a5003631f80dd11f10016914800b02a60014061803f04120e34854805b001a0df4042801312610036006870b012606a401780ad07f6012a01fc257010900160058051004e00fc105838d00c21244002809701d2036c63d400582a6001405380fd06ca0422030c051007e08241c6820b02a6009c03080ef01da03a4035808f02ca0df4086807507f6100422c408f80a2413c1d7838d011e024e11a8084811f02b40d485850d02195c168406b80a200fc105838d00c203b41f240618016029c07e805b8dae004c47e4027805a0144013805b00d6018426c849e80a30b941de83bb0daa522a013c02d0042054c01f820b04120e344eb88fd005e0ef40138107046a053c01a80e9030100fe1288168804300fc02880608017002c1718c0d07761b54047400b8696002c34782e300422754110808f0fa60f92005c34b0015022e852803a80d7011c016806a8087002406e8001006200ec0218009022601ca021c04319e200c427780d881133c7c021408181b2014c04091cc810f001c9494041806213bc020811b0e3a411c06540418112046c04290611baa45a4020811c80f323bc042405d915a010a015c08709d2003c04391730102024402e84dd01b2014c38f8855213e1e2469281f303de46bc08d81b3007601e401590610126022a03cc73d04c6190c03c40878e7a003c04385ab0c0e098c0424093a3ee0262043c0870113190c04240878102180c13183f100550176007803d0102024411e873d00ae036402987cf10aa1fcc69291af0076017485084890816118403c85a9160202648fb8023018d01e620580d300123d2c852405d89ba180a01ec68d0079001e34b86990076017400340758afa1442037c57d0bb500462cc801080d7166c00840618b3a004202ec4710021016e23b801080a311e4008404f8b8e0042026c1cb0021011e0e18010807f1434008402d8b4e0042012c5a30021006e2d080108033141c008401784a20092009c6210231003e3478c8923de003c42a87c5002600b400d807b002e00b4009801b003100b60168053001e32248f7883f10fa004c0278121019a08fc287807b17da516c43a80730b6e02bc8e4803a805b004c03a807b0d1e32248f7800f10aa1f14016801781520b5400b402d802601d400cc07b001e32248f7883f10fa0132009c00f191247bc42a87c50d1e004c05482d505c601ec00bc3a70089004e008800f191247bc009800305fa0262009c011001e32248f7800900ca13dc41f804700b5003e6448009002e004400780d51c1602ec2dd80130122137c5c7803b01be1a3c00c84611ed61a5c01f858b00a200b45118e110136451c1418064805b002400880bb0b76137c5c7802d007501460098091001e035470580bb09be005c00885bb191200240d591850132208c00187fd00ca034c89b402d817600b4032819f140a451a01fc0170022003c06a8e0b0176322400485bb0026024426f8b8f00761a3c7b58ceb012a096403580be8033024405d84df00220064001806501a63cec7c98842803302ec00880991a3a021c0cf4013801e005c00880d50b66028405980bb002a01940ad8061006a067c071805104ae3f1c67f80bf024608bc11993e90ab211140094017807e024402e84710242005c06a8e0b01ca006436b939103d1017601f80911912002401d8471024203547ad8c7300dd013e34b8699178a00ea01fcc89001211f402e801b00f603542d38e0b017600fc34b945713b21a3c16e8f6b08f211dc02785d701a2026412881bd071a08245f6802f015e01cc09580e100c9013e23b8e0b0b4e30f48a7804e807f382c05d84df08fa006c03d8c89001201e403280d301120264283803f012602ac2db870f091d02ae8c2882310421ff4a5d4093888a322c91980730b6e1bdc87c403f888a1c148a38ab91916058499a8e11007e2cb2044c563035501e6001876b013200d42b581aa80bb024464480090076003c06a8e0b0176137c5c7857b0b7a102c069805d0131016e43e805a80d316dc2dd85bd002212c404c401f80f60efc42a88131a4a1a3400f80110b761de40ea91c900a601cc01d80ab18a2451c028811e803f01ec1df82eb003e00ec17c91c90512026200fc4710c3601e45e280c90d2e007c014827f10ce01a404c408389be0242023c68f05c6003c054942d0f5221f4409804708c2161c0d98c0d07760d741e392c300e5011e05b85790c360f1c8d7803a801f1a3c171800f0152000403986f7016a00441a58083117e186c35286a3016e1184023887d0e621ccc2dd83c70f4202ea041c34b03be0a141718609001200ec8a08088801f1a3c17182eb01623b540048e0b26f6262c05d8083050a003c01d4047902a02d400891f90132011c0018065238a382c05d4047902a1fbc05a801105c6014c02380bb1f7e06cc0f18c0d0776089c7c586d507aa02445218ff101a1011e40a80b50022))) (q (ReplayFast.packedGroup 5 0x26437a8065236202ec0cf8005107e16f4062805310fa1cc40058071000d007601880650022026427a802100f6039c0138009003e02449278019033d004601880210022009c02280090042004403d8057003e513c43e80e701a630ac00e4027804200c4073807b2362000434580730dee0f2442a904b0f8a3d9c05440218062003a00ec03b01d63a04438401b80c6137c02c401980020222008c00500620044001805301b2015c8d888551a4a006405d8243006a12e403986f70036472494981170075006e8d887cf0e922154692823d0bce16ec00e800700364284048401d8ec61cca00dd1b1000e034c04880210011006600191b101b21f3c3a48011047a1cf400d80190b6e00ac30183c70e5e137481d401b8036013c4a180848033010439e91b110aa34943a087ff00ca500400e80268023000c8d880110e7a010400e80808023036401480bb005a000c8d8886d105200442f98069001500462db8019000646c43e7874910aa34942f1923300761a6480f821d0d6a0f1c0bf833f03e23af4153804d002100b60018065236224a483d8091228e021c25c86f700e500a605d800323622154692886d105201947d985bb1a9a451c8e484dd140a00ea012c0572142014a001c27d00063d5c02184ff0002009406b81271d4e000c790881d088a1c142d4934d1da5000e0148705088a000c21080ce8007009400084ff0052035c09c8ea71572068433c8003002a281401c8049040d00a60128029295a1cac0aa810b010900a6018827d0006005405d803b001200348f787cf0e9203745158090801b039c00680d8804b09f400184ff1fa63f449ae8009081600c406c8025185600ea012ce3b004a13fc8308ab90cf208dc042804900dd007e02b83a30dba00f405d8015003e0192013c40b01a600248e4868b01150016006868b000900863e791810fe60a1494184cf02b1002e04180ba800b019c00280150016000400bc077004d00362778017001a4ac405d400d801a008401880988043008400b80290016000401384f90b7200c4039808301f500a6005803e804f130401a4017804200342778009002e067c04c80d300ca024488087fd1046061c05d402189de00540164017a5ea0212006c085001a04bca34400d9b2e009c0108509001613bc3108d97005a095c00487230e563bd400b8dbb07d20cfc66e90ab078e0ecc1d8847506f2027401b869700761ba4006402189de365c0168257004224c42d680290c460f54215802f1dea33742209334805b1a340024021808e00b40108153071a24c2017c02f05ce330c34384d318f500fe023802302e616c4023802102a62fec963402780ce) (q (ReplayFast.packedGroup 3 0x3600380030182018c05192950026346a005c007004601e400380091c060014000801101aa47bc00640058022003c003801500320014005401d907e21f472485bd0119002e00e840b002247bc048800b004900760008085000e00747e68084803b000c2c5807f08b63c342648fe480330024003936f0012001c00c828b053a184c319888f1ae5006600494af000d00360038003013202ec03d877500e50026003829f0086001c00a829f001200448f7800d003200ec17c80ba801b001c14f8011001e003200cc03b000e000c03e809f09be037410e40118172001e0188021003a001c00280d8800f007401880110032) (ReplayFast.packedGroup 2 0x71b000e01740058005001200440038003002a380c8f7802101ce2154409800100c6028c00d800d0e460072000c011000e002470191ef0006002c06080150002001401080e7107e21f400784f90ea221c400b8032801f001c00188710149)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39521 : (runProg 6 (evenMask 217) (s39521,get4 s39521 0) p39521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h56 h63 h64 h69 h84 h94 h96 h100 h108 h116 h117 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z691,Z5031,Z691,Z691⟩,⟨(R u65 Z1700 65),(R Z6990 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2501 u108 108)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z5380 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z7263 u116 116),Z1931,Z1931⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4350,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1102 u54 54),Z5791,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2115 121),(R Z7827 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z551,Z4820,Z551,Z551⟩,⟨Z1378,(R Z6744 u108 108),Z1378,Z1378⟩,(R (R Z2316 u46 46) u61 61),Z3452⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z722 7),(R Z5206 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1752 100),Z7044,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z293,Z4026,Z293,Z293⟩,⟨Z909,Z5421,Z909,Z909⟩,⟨Z1968,(R (R Z7393 u108 108) u116 116),Z1968,Z1968⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z462,Z4631,Z462,Z462⟩,⟨(R u7 Z1143 7),Z5845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2161 u46 46),(R u126 Z3200 126)⟩,⟨⟨Z574,Z4876,Z574,Z574⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R Z6789 u108 108),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,(R u126 Z2377 126),Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z765,Z5298,Z765,Z765⟩,⟨(R u100 Z1796 100),(R Z7124 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2619⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),Z5494,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),Z7598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z486,Z4746,Z486,Z486⟩,⟨(R u56 Z1198 56),Z6181,(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2210,Z3319⟩,⟨⟨Z632,(R Z4937 u26 26),Z632,Z632⟩,⟨(R u62 Z1510 62),Z6886,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2411 63),Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z802,(R Z5333 u26 26),Z802,Z802⟩,⟨Z1871,(R Z7198 u108 108),Z1871,Z1871⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z341 7),(R Z4283 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1056 117),Z5738,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2052 u36 36),(R (R Z7683 u108 108) u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z523,(R Z4790 u26 26),Z523,Z523⟩,⟨(R u121 Z1277 121),(R Z6666 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2241,Z3386⟩,⟨⟨Z658,Z4973,Z658,Z658⟩,⟨(R u96 Z1642 96),Z6908,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2454,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z701 u94 94),Z5042,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z7017,Z1706,Z1706⟩,(R Z2505 u108 108)⟩,⟨⟨Z247,(R Z3911 u26 26),Z247,Z247⟩,⟨(R u84 Z892 84),(R Z5385 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7275,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4535,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5800,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z7832 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z555,Z4853,Z555,Z555⟩,⟨Z1385,Z6751,Z1385,Z1385⟩,(R Z2321 u61 61),Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z5230,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R Z7051 u116 116),Z1757,Z1757⟩,Z2576⟩,⟨⟨(R Z297 u69 69),(R Z4058 u26 26),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z938 u20 20),Z5467,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,(R Z7464 u108 108),Z1973,Z1973⟩,(R u56 Z2884 56)⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨(R u7 Z1149 7),Z6018,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2180,(R u126 Z3205 126)⟩,⟨⟨(R Z594 u108 108),Z4883,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1470 u61 61),Z6811,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2386 126),Z3533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z779 u32 32),(R Z5316 u26 26),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1808,Z7155,Z1808,Z1808⟩,Z2634⟩,⟨⟨(R u71 Z329 71),(R Z4255 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5540,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2010 71),Z7615,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z490,Z4770,Z490,Z490⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6390,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2226,Z3335⟩,⟨⟨Z641,(R Z4943 u26 26),Z641,Z641⟩,⟨(R u63 Z1566 63),Z6890,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2429,Z3594⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z811,(R Z5363 u26 26),Z811,Z811⟩,⟨Z1899,Z7220,Z1899,Z1899⟩,(R u56 Z2667 56)⟩,⟨⟨(R u71 Z361 71),(R Z4289 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),Z5755,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2067 100),(R Z7723 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3018⟩,⟨⟨Z531,(R Z4794 u26 26),Z531,Z531⟩,⟨Z1322,(R Z6702 u116 116),Z1322,Z1322⟩,Z2248,Z3415⟩,⟨⟨Z666,Z5006,Z666,Z666⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z6928 u108 108),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2472,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z705,(R Z5194 u26 26),Z705,Z705⟩,⟨(R u100 Z1739 100),(R Z7031 u108 108),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2516 57)⟩,⟨⟨Z270,(R Z3985 u26 26),Z270,Z270⟩,⟨Z899,(R Z5392 u26 26),Z899,Z899⟩,⟨Z1954,(R Z7289 u108 108),Z1954,Z1954⟩,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z427 65),Z4571,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),Z5817,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,(R Z7845 u108 108),Z2131,Z2131⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z560 28),Z4862,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),Z6758,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2334,Z3472⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u71 Z745 71),Z5270,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),Z7077,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z943,Z5475,Z943,Z943⟩,⟨Z1977,(R (R Z7484 u108 108) u116 116),Z1977,Z1977⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨⟨Z478,Z4702,Z478,Z478⟩,⟨(R u71 Z1165 71),Z6033,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2187,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4892,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1485,(R Z6867 u116 116),Z1485,Z1485⟩,(R u126 Z2393 126),Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z787 96),(R Z5320 u26 26),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1851 100),Z7164,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2652⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4271 u26 26),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5572,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7630 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z503,Z4777,Z503,Z503⟩,⟨Z1235,Z6514,Z1235,Z1235⟩,Z2233,Z3353⟩,⟨⟨(R Z649 u69 69),(R Z4947 u26 26),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1580 96),Z6895,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2438,Z3606⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3876,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z840 65),(R Z5367 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),(R Z7234 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u71 Z365 71),(R Z4295 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨(R Z2080 u120 120),(R Z7729 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨Z540,Z4804,Z540,Z540⟩,⟨Z1341,Z6714,Z1341,Z1341⟩,Z2255,Z3427⟩,⟨⟨(R Z677 u46 46),Z5015,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1663 1),Z6956,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2479 u64 64),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R Z5200 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z7037,Z1746,Z1746⟩,(R u121 Z2542 121)⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,⟨(R u84 Z904 84),(R Z5401 u26 26),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1960,(R Z7339 u108 108),Z1960,Z1960⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z436,Z4599,Z436,Z436⟩,⟨(R u7 Z1135 7),Z5826,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7852 u116 116),Z2151,Z2151⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u28 Z565 28),Z4869,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1404 28),(R Z6762 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2344 u125 125),Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z5278,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z7092,Z1791,Z1791⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z950 84),Z5483,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R Z7559 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z482,Z4741,Z482,Z482⟩,⟨(R u71 Z1172 71),(R Z6094 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2196,(R u126 Z3302 126)⟩,⟨⟨Z626,Z4930,Z626,Z626⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6881 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2402,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z798 96),(R Z5329 u26 26),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7169 u108 108),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2658⟩,⟨⟨(R u7 Z337 7),(R Z4277 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1049 u53 53),Z5715,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2023 71),Z7670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z517,(R Z4784 u26 26),Z517,Z517⟩,⟨(R u121 Z1270 121),Z6642,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2237 u108 108),Z3373⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨(R u96 Z1585 96),(R Z6899 u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R Z2450 u127 127),Z3613⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3880,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z849 65),(R Z5374 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z7246 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z369 71),Z4326,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1093,Z5774,Z1093,Z1093⟩,⟨(R u57 Z2095 57),(R (R Z7792 u108 108) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z545,Z4811,Z545,Z545⟩,⟨(R u28 Z1349 28),Z6732,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2267 u36 36),Z3443⟩,⟨⟨Z682,Z5023,Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z6969 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2488,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z693,Z5036,Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z7005 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2502 u108 108)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,(R Z5382 u26 26),Z859,Z859⟩,⟨Z1937,Z7269,Z1937,Z1937⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u1 Z392 1),Z4351,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5794,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R (R Z7828 u108 108) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u28 Z552 28),Z4824,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1379,(R Z6746 u116 116),Z1379,Z1379⟩,(R (R Z2318 u46 46) u61 61),Z3454⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z5225,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1753 100),Z7048,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R Z294 u69 69),Z4030,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z915,Z5464,Z915,Z915⟩,⟨Z1969,(R Z7395 u116 116),Z1969,Z1969⟩,(R u117 Z2863 117)⟩,⟨⟨Z467,Z4650,Z467,Z467⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2162 u46 46),(R u126 Z3201 126)⟩,⟨⟨Z577,Z4877,Z577,Z577⟩,⟨Z1447,Z6790,Z1447,Z1447⟩,(R u126 Z2380 126),Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z771,Z5301,Z771,Z771⟩,⟨(R u100 Z1797 100),Z7125,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2620⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z5497,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R Z7601 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z487,Z4749,Z487,Z487⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6226 u116 116),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2212,Z3322⟩,⟨⟨Z635,(R Z4938 u26 26),Z635,Z635⟩,⟨(R u62 Z1520 62),Z6887,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u63 Z2413 63),Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z803 96),(R Z5334 u26 26),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1894 u53 53),Z7199,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z342 7),(R Z4285 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1058 117),Z5741,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z2057 100),(R Z7687 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z525,(R Z4791 u26 26),Z525,Z525⟩,⟨(R u121 Z1279 121),Z6678,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2243,Z3388⟩,⟨⟨Z660,Z4974,Z660,Z660⟩,⟨(R u96 Z1652 96),(R Z6913 u108 108),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2459,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z702 u94 94),Z5045,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R Z7020 u116 116),Z1712,Z1712⟩,(R Z2506 u108 108)⟩,⟨⟨Z264,Z3955,Z264,Z264⟩,⟨(R u84 Z894 84),(R Z5388 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7279 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u65 Z421 65),Z4546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),Z5802,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z7837 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u28 Z556 28),Z4857,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1386,Z6752,Z1386,Z1386⟩,Z2325,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),Z5233,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z7052,Z1763,Z1763⟩,(R Z2581 u54 54)⟩,⟨⟨(R Z298 u69 69),(R Z4059 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z940 u20 20),Z5468,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,Z7465,Z1974,Z1974⟩,(R u56 Z2885 56)⟩,⟨⟨Z473,Z4674,Z473,Z473⟩,⟨(R u71 Z1158 71),(R Z6022 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2183 u108 108),(R u126 Z3207 126)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4884,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1472 u61 61),(R Z6854 u116 116),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2388 126),Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z780,(R Z5317 u26 26),Z780,Z780⟩,⟨Z1817,(R Z7156 u116 116),Z1817,Z1817⟩,Z2635⟩,⟨⟨(R u71 Z330 71),(R Z4257 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5542,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2012 71),(R Z7616 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z491,Z4774,Z491,Z491⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z6442 u116 116),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2228,Z3337⟩,⟨⟨Z644,(R Z4944 u26 26),Z644,Z644⟩,⟨(R u63 Z1569 63),Z6892,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2431,Z3595⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3873,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z814 1),(R Z5364 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),(R Z7223 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2668⟩,⟨⟨(R u71 Z362 71),(R Z4290 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5756,Z1076,Z1076⟩,⟨(R u100 Z2069 100),(R Z7725 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z532,(R Z4797 u26 26),Z532,Z532⟩,⟨(R (R Z1336 u92 92) u94 94),Z6705,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2249,Z3422⟩,⟨⟨(R Z674 u46 46),Z5007,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6930 u116 116),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R (R Z2475 u46 46) u64 64),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R Z5197 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),(R (R Z7032 u108 108) u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2535 121)⟩,⟨⟨Z285,(R Z3986 u26 26),Z285,Z285⟩,⟨(R u84 Z901 84),(R Z5395 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1955,(R Z7292 u116 116),Z1955,Z1955⟩,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z428 65),Z4590,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u94 94),Z5818,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R (R Z7849 u108 108) u116 116),Z2136,Z2136⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z562 28),Z4863,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1390 u92 92),Z6759,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2336,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),Z5271,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),(R Z7078 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2605⟩,⟨⟨(R u7 Z309 7),(R Z4189 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z945 84),Z5476,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z7486 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨Z479,Z4703,Z479,Z479⟩,⟨(R u71 Z1167 71),Z6058,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2188 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨Z1487,(R Z6870 u108 108),Z1487,Z1487⟩,(R u126 Z2394 126),Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z790 96),(R Z5321 u26 26),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1857 100),(R Z7165 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2655⟩,⟨⟨Z334,(R Z4273 u26 26),Z334,Z334⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5575,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7632 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨(R u57 Z1248 57),(R Z6526 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2234,Z3355⟩,⟨⟨(R Z650 u69 69),(R Z4950 u26 26),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1581 96),Z6896,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2440,Z3608⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3877,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z843 65),(R Z5368 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,(R Z7236 u116 116),Z1908,Z1908⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z366 71),(R Z4305 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1087,Z5768,Z1087,Z1087⟩,⟨Z2083,(R Z7732 u116 116),Z2083,Z2083⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z541,Z4806,Z541,Z541⟩,⟨(R u28 Z1342 28),(R Z6727 u108 108),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2258,Z3428⟩,⟨⟨(R Z678 u46 46),Z5016,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1666 1),(R Z6957 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2480 u46 46) u64 64),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R Z5201 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1749 100),Z7038,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z290,Z4014,Z290,Z290⟩,⟨(R u84 Z905 84),(R Z5403 u26 26),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1961,(R Z7349 u108 108),Z1961,Z1961⟩,(R u56 Z2831 56)⟩,⟨⟨Z440,Z4603,Z440,Z440⟩,⟨(R u7 Z1137 7),Z5830,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2157 u46 46),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,⟨⟨(R u28 Z566 28),Z4870,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),Z6772,(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32)⟩,(R Z2345 u125 125),Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,Z5283,Z754,Z754⟩,⟨(R u100 Z1792 100),(R Z7114 u108 108),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2611⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z952 84),Z5488,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z7564 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z483,Z4742,Z483,Z483⟩,⟨(R u71 Z1174 71),Z6110,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2198,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z628,Z4931,Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6883 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u63 Z2404 63),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,(R Z5330 u26 26),Z799,Z799⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7184 u108 108),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2659⟩,⟨⟨(R u7 Z338 7),(R Z4278 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z5719,Z1051,Z1051⟩,⟨Z2024,(R Z7671 u116 116),Z2024,Z2024⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z518,(R Z4785 u26 26),Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z6646 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2238 u108 108),Z3382⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨(R Z1605 u127 127),Z6900,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2451 u127 127),Z3620⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3881,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z851 65),(R Z5375 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u69 69),Z7247,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z370 71),Z4334,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1098 u54 54),Z5777,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2097 57),(R Z7804 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z546,Z4815,Z546,Z546⟩,⟨Z1355,Z6733,Z1355,Z1355⟩,(R Z2268 u36 36),Z3445⟩,⟨⟨Z683,Z5027,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z6978 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2489,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z696,Z5037,Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z7012 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2503 u108 108)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,(R Z5383 u26 26),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z7271,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,Z5796,Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z7830 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z553,Z4849,Z553,Z553⟩,⟨Z1381,Z6748,Z1381,Z1381⟩,(R (R Z2319 u46 46) u61 61),Z3455⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z5226,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1754 100),(R Z7049 u108 108),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2560⟩,⟨⟨(R Z295 u69 69),Z4031,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z917,Z5465,Z917,Z917⟩,⟨Z1971,(R Z7430 u108 108),Z1971,Z1971⟩,(R u117 Z2864 117)⟩,⟨⟨Z469,Z4654,Z469,Z469⟩,⟨(R u7 Z1146 7),Z5986,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2167,(R u126 Z3202 126)⟩,⟨⟨Z583,Z4878,Z583,Z583⟩,⟨Z1461,(R Z6791 u116 116),Z1461,Z1461⟩,(R u126 Z2382 126),Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z773,Z5305,Z773,Z773⟩,⟨(R u100 Z1799 100),(R Z7126 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2623⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1002 84),Z5501,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z7602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z488,(R Z4768 u26 26),Z488,Z488⟩,⟨(R u84 Z1209 84),Z6282,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2213,Z3326⟩,⟨⟨Z637,(R Z4941 u26 26),Z637,Z637⟩,⟨(R (R Z1521 u26 26) u32 32),Z6888,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,Z2423,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z804 96),(R Z5335 u26 26),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1897 u53 53),(R Z7200 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z4286 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u117 Z1064 117),Z5745,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2058,(R Z7710 u116 116),Z2058,Z2058⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z526,(R Z4792 u26 26),Z526,Z526⟩,⟨(R u121 Z1280 121),(R Z6682 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2245,Z3390⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6915 u116 116),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2461,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z703 u94 94),Z5049,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R Z7023 u108 108),Z1729,Z1729⟩,Z2507⟩,⟨⟨Z267,Z3974,Z267,Z267⟩,⟨Z895,(R Z5390 u26 26),Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7287 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u65 Z422 65),Z4554,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),Z5805,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7843 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨Z557,Z4859,Z557,Z557⟩,⟨Z1387,Z6755,Z1387,Z1387⟩,Z2330,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),Z5268,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z7064 u108 108),Z1765,Z1765⟩,(R Z2582 u54 54)⟩,⟨⟨(R u7 Z304 7),Z4062,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z941 u20 20),Z5471,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,(R Z7481 u116 116),Z1975,Z1975⟩,(R u56 Z2888 56)⟩,⟨⟨Z476,Z4675,Z476,Z476⟩,⟨(R u71 Z1161 71),Z6029,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2185 u108 108),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4887,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1473 u61 61),(R Z6865 u108 108),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u126 Z2390 126),Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z783 u32 32),(R Z5318 u26 26),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1845 100),Z7158,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2637⟩,⟨⟨(R u71 Z331 71),(R Z4258 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5553,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2013 71),(R Z7627 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z492,Z4775,Z492,Z492⟩,⟨(R u96 Z1222 96),Z6506,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2230,Z3351⟩,⟨⟨(R Z646 u69 69),(R Z4945 u26 26),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u63 Z1572 63),Z6893,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2432,Z3596⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z817 1),(R Z5365 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z7224,Z1902,Z1902⟩,(R u56 Z2671 56)⟩,⟨⟨(R u71 Z363 71),(R Z4291 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5759,Z1077,Z1077⟩,⟨Z2071,(R Z7727 u108 108),Z2071,Z2071⟩,(R u57 Z3020 57)⟩,⟨⟨Z535,Z4802,Z535,Z535⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6710 u116 116),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2252,Z3424⟩,⟨⟨(R Z675 u46 46),Z5012,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6939,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R (R Z2477 u46 46) u64 64),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R Z5198 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),(R Z7034 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z287,(R Z3987 u26 26),Z287,Z287⟩,⟨(R u84 Z902 84),(R Z5397 u26 26),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1956,Z7304,Z1956,Z1956⟩,(R u126 Z2818 126)⟩,⟨⟨(R u65 Z430 65),Z4594,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,Z5821,Z1129,Z1129⟩,⟨Z2138,(R Z7850 u108 108),Z2138,Z2138⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z563 28),Z4866,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1391 u92 92),(R Z6760 u108 108),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2339,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),Z5272,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u36 36),Z7079,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2607 u116 116)⟩,⟨⟨(R u7 Z314 7),(R Z4191 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),Z5479,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z7509,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨Z480,Z4734,Z480,Z480⟩,⟨(R u71 Z1169 71),Z6082,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2189,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z609,(R Z4921 u26 26),Z609,Z609⟩,⟨Z1490,(R Z6878 u108 108),Z1490,Z1490⟩,Z2396,Z3550⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,⟨(R u96 Z794 96),(R Z5322 u26 26),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7167 u108 108),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2656⟩,⟨⟨(R u7 Z335 7),(R Z4274 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z5579,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7640,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z514,Z4779,Z514,Z514⟩,⟨(R u121 Z1265 121),(R Z6594 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2235,Z3357⟩,⟨⟨(R Z651 u69 69),Z4956,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1582 96),(R Z6897 u108 108),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2448 u127 127),Z3609⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3878,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z845 65),(R Z5371 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z7240,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u71 Z367 71),(R Z4306 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,Z5769,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z7789 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z543,Z4807,Z543,Z543⟩,⟨(R u28 Z1346 28),(R Z6729 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2261,Z3430⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R u1 Z1672 1),Z6964,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2482,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R Z5202 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),Z7039,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2547 121)⟩,⟨⟨Z291,Z4022,Z291,Z291⟩,⟨(R u84 Z906 84),(R Z5406 u26 26),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1962,(R Z7373 u108 108),Z1962,Z1962⟩,(R u56 Z2832 56)⟩,⟨⟨Z453,Z4614,Z453,Z453⟩,⟨(R u7 Z1139 7),Z5838,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2159 u46 46),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,⟨⟨Z568,Z4871,Z568,Z568⟩,⟨(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),(R Z6775 u108 108),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32)⟩,(R Z2346 u125 125),Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z5292,Z758,Z758⟩,⟨(R u100 Z1793 100),Z7115,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2612 u116 116)⟩,⟨⟨(R u71 Z319 71),Z4223,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,Z5489,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z7576 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z484,Z4744,Z484,Z484⟩,⟨(R u71 Z1175 71),(R Z6154 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2204,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z629,Z4932,Z629,Z629⟩,⟨(R (R Z1498 u94 94) u125 125),Z6884,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u63 Z2407 63),Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z800 96),(R Z5331 u26 26),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7186 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 Z339 7),(R Z4279 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1053 117),Z5723,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,(R Z7680 u116 116),Z2030,Z2030⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z519,(R Z4788 u26 26),Z519,Z519⟩,⟨(R u121 Z1274 121),Z6654,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2239 u108 108),Z3384⟩,⟨⟨Z655,Z4969,Z655,Z655⟩,⟨(R u96 Z1640 96),Z6902,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2452 u127 127),Z3642⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3882,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z853 65),(R Z5376 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z7261 u108 108),Z1924,Z1924⟩,(R u117 Z2761 117)⟩,⟨⟨Z386,Z4342,Z386,Z386⟩,⟨(R Z1100 u54 54),Z5781,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2099 57),Z7809,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z547,Z4816,Z547,Z547⟩,⟨Z1358,Z6741,Z1358,Z1358⟩,Z2295,Z3447⟩,⟨⟨Z685,Z5029,Z685,Z685⟩,⟨(R u65 Z1695 65),Z6979,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2495,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z699 u94 94),Z5040,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z7014 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2504⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z5384 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1946 u46 46),(R Z7274 u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4403,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z5797,Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z7831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z554 28),Z4852,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,Z6749,Z1384,Z1384⟩,(R (R Z2320 u46 46) u61 61),Z3456⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z5229,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z7050,Z1756,Z1756⟩,Z2563⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z935,Z5466,Z935,Z935⟩,⟨Z1972,Z7463,Z1972,Z1972⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z470,Z4655,Z470,Z470⟩,⟨(R u7 Z1148 7),Z6010,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2171,(R u126 Z3204 126)⟩,⟨⟨(R Z593 u92 92),Z4881,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1469 u61 61),Z6809,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2384 126),Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R Z5313 u26 26),Z776,Z776⟩,⟨Z1805,(R Z7143 u116 116),Z1805,Z1805⟩,Z2632⟩,⟨⟨(R u71 Z328 71),(R Z4254 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1008 84),Z5537,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2007 71),(R Z7603 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z489,Z4769,Z489,Z489⟩,⟨(R u96 Z1210 96),Z6338,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2214,Z3328⟩,⟨⟨Z638,(R Z4942 u26 26),Z638,Z638⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,Z2428,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z806,(R Z5338 u26 26),Z806,Z806⟩,⟨Z1898,(R Z7211 u108 108),Z1898,Z1898⟩,Z2665⟩,⟨⟨(R u7 Z344 7),(R Z4287 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1067 117),Z5754,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2061 100),Z7717,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z529,(R Z4793 u26 26),Z529,Z529⟩,⟨Z1282,Z6686,Z1282,Z1282⟩,Z2246,Z3413⟩,⟨⟨Z664,Z5005,Z664,Z664⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6920,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2463,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z704 u94 94),(R Z5193 u26 26),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,(R Z7029 u116 116),Z1732,Z1732⟩,(R u57 Z2509 57)⟩,⟨⟨Z268,Z3982,Z268,Z268⟩,⟨Z897,(R Z5391 u26 26),Z897,Z897⟩,⟨Z1951,(R (R Z7288 u108 108) u116 116),Z1951,Z1951⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z5809,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z7844 u108 108) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u28 Z558 28),Z4861,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),Z6757,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2332,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z742 71),Z5269,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,Z7071,Z1779,Z1779⟩,(R Z2585 u54 54)⟩,⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z942 u20 20),Z5474,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1976,(R Z7483 u108 108),Z1976,Z1976⟩,(R u56 Z2897 56)⟩,⟨⟨Z477,Z4686,Z477,Z477⟩,⟨(R u71 Z1163 71),Z6030,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2186 u108 108),(R u63 Z3231 63)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4889,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1484,Z6866,Z1484,Z1484⟩,(R u126 Z2391 126),Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z784 u32 32),(R Z5319 u26 26),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1848 100),(R Z7163 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2651⟩,⟨⟨(R u71 Z332 71),(R Z4259 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5557,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2016 71),(R (R Z7628 u108 108) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z493,Z4776,Z493,Z493⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6510,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2232,Z3352⟩,⟨⟨(R Z647 u69 69),(R Z4946 u26 26),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1574 u32 32),Z6894,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2434,Z3602⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3875,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z823 1),(R Z5366 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1903 117),(R Z7225 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u56 Z2677 56)⟩,⟨⟨(R u71 Z364 71),(R Z4294 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,Z5763,Z1079,Z1079⟩,⟨(R u100 Z2074 100),(R (R Z7728 u108 108) u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z538,Z4803,Z538,Z538⟩,⟨(R (R Z1340 u92 92) u94 94),Z6713,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2254,Z3425⟩,⟨⟨(R Z676 u46 46),Z5014,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1659,(R Z6942 u108 108),Z1659,Z1659⟩,(R (R Z2478 u46 46) u64 64),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),(R Z5199 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z7036 u116 116),Z1743,Z1743⟩,(R u121 Z2541 121)⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,⟨(R u84 Z903 84),(R Z5398 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,(R Z7328 u108 108),Z1957,Z1957⟩,Z2825⟩,⟨⟨(R u65 Z431 65),Z4597,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5823,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R (R Z7851 u108 108) u116 116),Z2145,Z2145⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z564,Z4868,Z564,Z564⟩,⟨(R Z1392 u92 92),Z6761,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2342 u125 125),Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u36 36),(R Z7080 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 Z315 7),Z4194,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z948 84),Z5482,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),Z7519,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨⟨Z481,(R Z4735 u26 26),Z481,Z481⟩,⟨(R u71 Z1171 71),Z6090,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2194,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z625,Z4927,Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6879 u108 108) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2401,Z3574⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨(R u96 Z796 96),(R Z5325 u26 26),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7168 u108 108) u116 116),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2657⟩,⟨⟨(R u7 Z336 7),(R Z4275 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1046 u53 53),Z5710,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2022 71),(R Z7663 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z515,Z4782,Z515,Z515⟩,⟨(R u121 Z1268 121),Z6634,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2236 u108 108),Z3359⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨(R u96 Z1584 96),Z6898,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2449,Z3611⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3879,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z847 65),(R Z5373 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),(R Z7244 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z368 71),(R Z4307 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1090,Z5772,Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R Z7791 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z544,Z4808,Z544,Z544⟩,⟨(R u28 Z1347 28),Z6731,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2264 u36 36),Z3439⟩,⟨⟨Z680,Z5022,Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z6967 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2484,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R Z5203 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),Z7042,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2548 121)⟩,⟨⟨Z292,Z4025,Z292,Z292⟩,⟨Z908,(R Z5410 u26 26),Z908,Z908⟩,⟨Z1966,(R Z7392 u108 108),Z1966,Z1966⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨(R Z461 u26 26),Z4622,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u7 Z1141 7),Z5841,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2160,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z573,Z4874,Z573,Z573⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6776,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R Z2347 u125 125),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z759,Z5296,Z759,Z759⟩,⟨(R u100 Z1794 100),(R Z7116 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2613⟩,⟨⟨(R u71 Z320 71),Z4226,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R u7 Z1993 7),Z7587,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z485,Z4745,Z485,Z485⟩,⟨Z1182,(R Z6162 u116 116),Z1182,Z1182⟩,Z2207,Z3318⟩,⟨⟨Z631,Z4935,Z631,Z631⟩,⟨(R u62 Z1509 62),Z6885,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2409 63),Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z801 96),(R Z5332 u26 26),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z7197,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u7 Z340 7),(R Z4282 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,Z5736,Z1054,Z1054⟩,⟨(R u56 Z2044 56),(R Z7682 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z522,(R Z4789 u26 26),Z522,Z522⟩,⟨(R u121 Z1276 121),Z6662,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2240 u108 108),Z3385⟩,⟨⟨Z657,Z4972,Z657,Z657⟩,⟨(R u96 Z1641 96),Z6904,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R Z2453 u127 127),Z3644⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3883,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z854 65),(R Z5377 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z7262,Z1925,Z1925⟩,(R u117 Z2764 117)⟩,⟨⟨Z387,Z4346,Z387,Z387⟩,⟨(R Z1101 u54 54),Z5790,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2112 121),(R Z7812 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z549 28),Z4817,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1367,Z6743,Z1367,Z1367⟩,Z2310,Z3449⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨(R u65 Z1698 65),Z6989,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2500,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39521 ok39521)
