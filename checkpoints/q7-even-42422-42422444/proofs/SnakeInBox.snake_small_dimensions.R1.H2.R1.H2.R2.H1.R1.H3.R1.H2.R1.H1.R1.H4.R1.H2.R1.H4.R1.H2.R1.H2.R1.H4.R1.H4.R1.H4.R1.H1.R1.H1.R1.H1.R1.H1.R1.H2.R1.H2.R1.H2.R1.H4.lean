import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s19412 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 119852807913524) (lf 548869) (lf 548869)) (node (lf 169328347856932) (lf 1053968771675144288) (lf 169328347856932) (lf 169328347856932)) (node (lf 15772442819) (lf 7453367404769078444074) (lf 15772442819) (lf 15772442819)) (lf 864793387331960843)) (node (node (lf 5436219409) (lf 136354878373942) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389105) (lf 1130493676490096662) (lf 106115691389105) (lf 106115691389105)) (lf 1859795) (lf 136350984929304)) (node (node (lf 2214830093) (lf 126456722784320) (lf 2214830093) (lf 2214830093)) (node (lf 129207314784459) (lf 138001058758704) (lf 129207314784459) (lf 129207314784459)) (lf 3195149) (lf 8633895967397272535068)) (node (node (lf 1400875) (lf 126457528107084) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (lf 3342687) (lf 1116994973712465964))) (node (node (node (lf 2483200005) (lf 16644882484) (lf 2483200005) (lf 2483200005)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 112163608428555)) (node (node (lf 46732801155093) (lf 981894682412531770) (lf 46732801155093) (lf 46732801155093)) (node (lf 13356277955) (lf 1130512368456482842) (lf 13356277955) (lf 13356277955)) (lf 1153058410315284664) (lf 136352327270424)) (node (node (lf 6375858207) (lf 1144050657679884352) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (lf 3522845) (lf 981894680399265820)) (node (node (lf 11068262641749675245580) (lf 16643702868) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 794701) (lf 6051207677487115059220) (lf 794701) (lf 794701)) (lf 3359103) (lf 8043699245025388494892))) (node (node (node (lf 1677860873) (lf 1116998272918487094) (lf 1677860873) (lf 1677860873)) (node (lf 9224218816401005428890) (lf 1130484879725854732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676941) (lf 139646433132555)) (node (node (lf 18143619768341) (lf 1144016568389894202) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311429) (lf 1130496975964553252) (lf 125907840311429) (lf 125907840311429)) (lf 1153058959936815292) (lf 128649974677528)) (node (node (lf 11208532131) (lf 139651399532628) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 3391797) (lf 8265123215508996046876)) (node (node (lf 8707709974640019669132) (lf 128658296356948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034212570) (lf 7969714098252183502870) (lf 15034212570) (lf 15034212570)) (lf 864776894657298443) (lf 136354744074284))) (node (node (node (lf 112711552966797) (lf 1008906378532257846) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691405495) (lf 1130488178797658132) (lf 106115691405495) (lf 106115691405495)) (lf 202317522141232) (lf 136355146186763)) (node (node (lf 102814874558611) (lf 9371999934020294885434) (lf 102814874558611) (lf 102814874558611)) (node (lf 114912455598217) (lf 1130512369261789222) (lf 114912455598217) (lf 114912455598217)) (lf 17249067233) (lf 774704901304713244)) (node (node (lf 125355399856260) (lf 15436906696) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544182333624451366932) (lf 6051252706886319079432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3350935) (lf 94563637559340)) (node (node (lf 401453) (lf 1035951074228043866) (lf 401453) (lf 401453)) (node (lf 141302345490593) (lf 6494001601647080685604) (lf 141302345490593) (lf 141302345490593)) (lf 981879282806915079) (lf 105558753935412)))) (node (node (node (node (lf 548899) (lf 128649974677556) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 16644882660) (lf 1499191) (lf 1499191)) (node (lf 1099008066820260036) (lf 7969885257028256448574) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 125356808290315)) (node (node (lf 1812127763) (lf 1144050657008795702) (lf 1812127763) (lf 1812127763)) (node (lf 106115557171377) (lf 138001058545686) (lf 106115557171377) (lf 106115557171377)) (lf 2040053) (lf 16643424280)) (node (node (lf 86322065875085) (lf 8265123235300205346880) (lf 86322065875085) (lf 86322065875085)) (node (lf 128657491853515) (lf 1130514568956166192) (lf 128657491853515) (lf 128657491853515)) (lf 3260687) (lf 8043618171436002656284)) (node (node (lf 12550774955) (lf 1117012568046256204) (lf 12550774955) (lf 12550774955)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (lf 3539307) (lf 1116998272247398444))) (node (node (node (lf 11074084997) (lf 900822192269770806) (lf 11074084997) (lf 11074084997)) (node (lf 16644513974) (lf 1103478674856214536) (lf 16644513974) (lf 16644513974)) (lf 1630363545429098538) (lf 15302459403)) (node (node (lf 10000416900) (lf 136352865140794) (lf 10000416900) (lf 10000416900)) (node (lf 13624729795) (lf 1130534358689366042) (lf 13624729795) (lf 13624729795)) (lf 2056427) (lf 123158724870168)) (node (node (lf 35736342700049) (lf 1008918480139583564) (lf 35736342700049) (lf 35736342700049)) (node (lf 936861435992506508) (lf 1130514570298343492) (lf 936861435992506508) (lf 936861435992506508)) (lf 3277089) (lf 1144024266984898588)) (node (node (lf 1351106279510409228) (lf 1053962166686400596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 630813) (lf 828750302298767380) (lf 630813) (lf 630813)) (lf 3539327) (lf 1008900880974118956))) (node (node (node (lf 13422895236) (lf 981894682144096310) (lf 13422895236) (lf 13422895236)) (node (lf 12685107357) (lf 1130493675819008012) (lf 12685107357) (lf 12685107357)) (lf 1957999) (lf 126458467663883)) (node (node (lf 48930482233367) (lf 8634058113476532584506) (lf 48930482233367) (lf 48930482233367)) (node (lf 1630279) (lf 138001058660388) (lf 1630279) (lf 1630279)) (lf 1720444884563640382) (lf 125358956036120)) (node (node (lf 11476983971) (lf 15436677206) (lf 11476983971) (lf 11476983971)) (node (lf 12396644407632502292496) (lf 5903624711100845686792) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3359031) (lf 1026943870812553244)) (node (node (lf 1564849) (lf 1144042956669141076) (lf 1564849) (lf 1564849)) (node (lf 17047478490) (lf 7305703369191469744150) (lf 17047478490) (lf 17047478490)) (lf 981870486713761803) (lf 1144050656337707052))) (node (node (node (lf 112161730035853) (lf 136351656345654) (lf 112161730035853) (lf 112161730035853)) (node (lf 17114341567) (lf 1103473178103300116) (lf 17114341567) (lf 17114341567)) (lf 1666396739890462770) (lf 109961631989784)) (node (node (lf 119857237680274) (lf 109964048384064) (lf 119857237680274) (lf 119857237680274)) (node (lf 972888033719779464) (lf 1130534359494672422) (lf 972888033719779464) (lf 972888033719779464)) (lf 17248821441) (lf 8264916049926136627228)) (node (node (lf 127005875298467) (lf 128658297127018) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 6125057697579801018376) (lf 52232641372183) (lf 52232641372183)) (lf 3473729) (lf 819749695819005996)) (node (node (lf 4362477585) (lf 1053967671760863322) (lf 4362477585) (lf 4362477585)) (node (lf 1153045214564909216) (lf 8781397866791225835556) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 102258474123275) (lf 112163608428596)))) (node (node (node (node (lf 1597573) (lf 126458467663924) (lf 1597573) (lf 1597573)) (node (lf 11437512780695877238806) (lf 139654621610110) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1099008066820014244) (lf 136351924568075)) (node (node (lf 10403111059) (lf 8043645209526441345082) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695665) (lf 1130534358420930582) (lf 141300197695665) (lf 141300197695665)) (lf 7986667575) (lf 136351656099864)) (node (node (lf 846764701413228684) (lf 1035951072483213376) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535388921925) (lf 1130522265537675312) (lf 44535388921925) (lf 44535388921925)) (lf 3277077) (lf 864776895999770652)) (node (node (lf 15772115115) (lf 8634085144969901506636) (lf 15772115115) (lf 15772115115)) (node (lf 1126021967331868826) (lf 6272586616372495335436) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457393) (lf 981894681473007660))) (node (node (node (lf 13221601413) (lf 1035930181090885686) (lf 13221601413) (lf 13221601413)) (node (lf 1414164371814629418) (lf 1130507969201946632) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 130307900137643) (lf 1008918473160097803)) (node (node (lf 47832447049751) (lf 8265060181606887161914) (lf 47832447049751) (lf 47832447049751)) (node (lf 15235375299) (lf 1130500274231050272) (lf 15235375299) (lf 15235375299)) (lf 2056429) (lf 16644636696)) (node (node (lf 87046201075363972919820312) (lf 1144026468960944204) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5436465227) (lf 1130534361642156102) (lf 5436465227) (lf 5436465227)) (lf 3260715) (lf 1117004868243521564)) (node (node (lf 130303739125925) (lf 126458870366292) (lf 130303739125925) (lf 130303739125925)) (node (lf 69825498701911) (lf 7969732111551181389844) (lf 69825498701911) (lf 69825498701911)) (lf 105557411430411) (lf 1144008871808499756))) (node (node (node (lf 352267) (lf 1053952276182155318) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 1130507969470382092) (lf 1564735) (lf 1564735)) (lf 16040943847) (lf 125359358738443)) (node (node (lf 48929945329673) (lf 8634085135074296856634) (lf 48929945329673) (lf 48929945329673)) (node (lf 15436677319) (lf 1103496268921569316) (lf 15436677319) (lf 15436677319)) (lf 141304358953183) (lf 125359358738456)) (node (node (lf 29140078338083) (lf 1008926176720978010) (lf 29140078338083) (lf 29140078338083)) (node (lf 15034097868) (lf 7010429355525432049672) (lf 15034097868) (lf 15034097868)) (lf 3359035) (lf 9371954881531346681884)) (node (node (lf 1958059) (lf 15436906582) (lf 1958059) (lf 1958059)) (node (lf 53332690018385) (lf 8191210135125922136086) (lf 53332690018385) (lf 53332690018385)) (lf 1053928081825431563) (lf 1053942375476805684))) (node (node (node (lf 1140957193) (lf 8634058111277509328950) (lf 1140957193) (lf 1140957193)) (node (lf 1144019871287689398) (lf 1130500273425743892) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 2007251) (lf 1053928081825431576)) (node (node (lf 1286173) (lf 136352865189952) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1130511270018580522) (lf 58829979623499) (lf 58829979623499)) (lf 3260675) (lf 1008892084880834588)) (node (node (lf 319525) (lf 139654621364350) (lf 319525) (lf 319525)) (node (lf 48934106603545) (lf 8781388844198808289288) (lf 48934106603545) (lf 48934106603545)) (lf 3195211) (lf 1116992774689177644)) (node (node (lf 3691421747) (lf 136354878668890) (lf 3691421747) (lf 3691421747)) (node (lf 7181459523) (lf 7969786163542802956324) (lf 7181459523) (lf 7181459523)) (lf 5771788299) (lf 15302459444)))) (node (node (node (node (lf 106663500726404) (lf 136354475016244) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107859607) (lf 1130484879457419272) (lf 101717107859607) (lf 101717107859607)) (lf 1108016365720846534) (lf 125357210992651)) (node (node (lf 14161240211) (lf 9371810782835944980538) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595480224) (lf 1130496975293464602) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17114783975) (lf 1053944574500093976)) (node (node (lf 4228128799) (lf 136354744238144) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 138001461477438) (lf 44535388872717) (lf 44535388872717)) (lf 3195163) (lf 9371810766343270563868)) (node (node (lf 26941055131685) (lf 136354878554188) (lf 26941055131685) (lf 26941055131685)) (node (lf 745557) (lf 7453250294686092181516) (lf 745557) (lf 745557)) (lf 3449251) (lf 1053952275511066668))) (node (node (node (lf 73735) (lf 900825490804703286) (lf 73735) (lf 73735)) (node (lf 105015911211163) (lf 1130517864806744072) (lf 105015911211163) (lf 105015911211163)) (lf 9224435015574619766954) (lf 15301509131)) (node (node (lf 12215050386) (lf 125356808503354) (lf 12215050386) (lf 12215050386)) (node (lf 125907840311491) (lf 1130517866417356832) (lf 125907840311491) (lf 125907840311491)) (lf 2105533) (lf 1008918473160097816)) (node (node (lf 12886220956) (lf 15302459476) (lf 12886220956) (lf 12886220956)) (node (lf 5302214727) (lf 1130534361910591562) (lf 5302214727) (lf 5302214727)) (lf 3440941) (lf 126454306865180)) (node (node (lf 103915460010125) (lf 15436906580) (lf 103915460010125) (lf 103915460010125)) (node (lf 105784551419033653416149022) (lf 8191246162823429537812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 15301017611) (lf 1026943871886295084))) (node (node (node (lf 80999653353768227677749252) (lf 8043699250522946633782) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 69823350956087) (lf 1130525561656688652) (lf 69823350956087) (lf 69823350956087)) (lf 909393) (lf 128658296356875)) (node (node (lf 85231410240267290920763402) (lf 1053968769125007418) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 110514274869385) (lf 1103478676869480486) (lf 110514274869385) (lf 110514274869385)) (lf 9445881521099734106334) (lf 128658296356888)) (node (node (lf 125905692565637) (lf 1144034165542338650) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (lf 3522875) (lf 136354878160924)) (node (node (lf 1071961176731369638) (lf 139653412798550) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 141302345490649) (lf 8781415875692177211418) (lf 141302345490649) (lf 141302345490649)) (lf 837764092583575559) (lf 1008908577555300404))) (node (node (node (lf 2214731785) (lf 8634085132875273601078) (lf 2214731785) (lf 2214731785)) (node (lf 175926223028256) (lf 1130525562193559572) (lf 175926223028256) (lf 175926223028256)) (lf 2023603) (lf 109962705862680)) (node (node (lf 15944730714125) (lf 1117004870659440704) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918090) (lf 1130522265135022122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3383707) (lf 136349911253020)) (node (node (lf 3288637449) (lf 126457528090700) (lf 3288637449) (lf 3288637449)) (node (lf 136354476007624) (lf 7969741112153366380552) (lf 136354476007624) (lf 136354476007624)) (lf 3408215) (lf 837764094328520748)) (node (node (lf 12282388643) (lf 126459139850336) (lf 12282388643) (lf 12282388643)) (node (lf 15369789603) (lf 7305703377987562766374) (lf 15369789603) (lf 15369789603)) (lf 128649974415371) (lf 139651399532596))))) (node (node (node (node (node (lf 155659) (lf 123151745450036) (lf 155659) (lf 155659)) (node (lf 169328347856916) (lf 136354878718048) (lf 169328347856916) (lf 169328347856916)) (node (lf 15772442787) (lf 7969903260431649685546) (lf 15772442787) (lf 15772442787)) (lf 918836583665713163)) (node (node (lf 1204243) (lf 1144040761404145718) (lf 1204243) (lf 1204243)) (node (lf 106115691389089) (lf 1130494776001740822) (lf 106115691389089) (lf 106115691389089)) (lf 1859763) (lf 13422198808)) (node (node (lf 10477894764999764770828) (lf 1053947873035190336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314768067) (lf 1130507971886301232) (lf 129207314768067) (lf 129207314768067)) (lf 3162383) (lf 900822190524940316)) (node (node (lf 58827831877675) (lf 136353132757068) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376087627) (lf 7969786148149640167432) (lf 6376087627) (lf 6376087627)) (lf 3359083) (lf 9371783753541599313964))) (node (node (node (lf 4630683653) (lf 136355146186804) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184567) (lf 1130493675550572552) (lf 136902151184567) (lf 136902151184567)) (lf 61030076801067) (lf 13422460939)) (node (node (lf 46732801187861) (lf 1008916280176803898) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624713411) (lf 1130514567479771162) (lf 13624713411) (lf 13624713411)) (lf 9445854497302812229816) (lf 112163608428568)) (node (node (lf 1318945) (lf 112163608494156) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 1130517868430622782) (lf 114912724033677) (lf 114912724033677)) (lf 3178785) (lf 125357748617244)) (node (node (lf 1351106279510458404) (lf 1008926169741606996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 794653) (lf 828744804740546580) (lf 794653) (lf 794653)) (lf 3383707) (lf 8265060173910305767468))) (node (node (node (lf 9739988966106397196292) (lf 918844287360794678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9224227823600260169882) (lf 1130488178260787212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906676909) (lf 15301525515)) (node (node (lf 13745439023113) (lf 8265123232001670463546) (lf 13745439023113) (lf 13745439023113)) (node (lf 918844288368394372) (lf 1103478676735262756) (lf 918844288368394372) (lf 918844288368394372)) (lf 2089087) (lf 16643686424)) (node (node (lf 11476967587) (lf 119860189937750) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 6124949611188743929864) (lf 7449862223) (lf 7449862223)) (lf 3424565) (lf 8634058096983858167836)) (node (node (lf 8707709976289488437388) (lf 16644882516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139653010940122) (lf 6125057705276382412822) (lf 139653010940122) (lf 139653010940122)) (lf 918820090991050763) (lf 136354878292012))) (node (node (node (lf 94568470126724) (lf 125356540067894) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953575611) (lf 1130491477332590612) (lf 12953575611) (lf 12953575611)) (lf 974947) (lf 139654620758027)) (node (node (lf 120407060603027) (lf 1144050657277231162) (lf 120407060603027) (lf 120407060603027)) (node (lf 119310502109321) (lf 1130514568285077542) (lf 119310502109321) (lf 119310502109321)) (lf 17249067201) (lf 6862963500321660567580)) (node (node (lf 125355869642884) (lf 128658162909290) (lf 125355869642884) (lf 125355869642884)) (node (lf 52232775721031) (lf 6125039683181291503624) (lf 52232775721031) (lf 52232775721031)) (lf 3375425) (lf 1008900880973856812)) (node (node (lf 4362477613) (lf 8634085152666482901082) (lf 4362477613) (lf 4362477613)) (node (lf 123709622460577) (lf 828753601907441700) (lf 123709622460577) (lf 123709622460577)) (lf 125355868651531) (lf 1008911876090232884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643686452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307581975) (lf 136355147186282) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820260004) (lf 8191246185913173721150) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 126456319918091)) (node (node (lf 10134659219) (lf 900825491073138746) (lf 10134659219) (lf 10134659219)) (node (lf 106115557171361) (lf 1130507970141470742) (lf 106115557171361) (lf 106115557171361)) (lf 2007269) (lf 109963377033240)) (node (node (lf 88521223348365) (lf 1035947773948280896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173263995074) (lf 1103496269726875696) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3293455) (lf 8264979100320919928860)) (node (node (lf 15772000427) (lf 9371927886321861476428) (lf 15772000427) (lf 15772000427)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (lf 3285391) (lf 918844286689706028))) (node (node (node (lf 13221568645) (lf 837769591886659638) (lf 13221568645) (lf 13221568645)) (node (lf 16644571321) (lf 1130500272620437512) (lf 16644571321) (lf 16644571321)) (lf 1630363545428901930) (lf 112155823800331)) (node (node (lf 10470203524) (lf 1144024268998164538) (lf 10470203524) (lf 10470203524)) (node (lf 14161600707) (lf 1130493677161185312) (lf 14161600707) (lf 14161600707)) (lf 2056411) (lf 15302459416)) (node (node (lf 53330676293657) (lf 126457529040972) (lf 53330676293657) (lf 53330676293657)) (node (lf 1062963875027697804) (lf 1130514570432561222) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227943) (lf 918820091528314908)) (node (node (lf 97318390292645) (lf 136354072313940) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826911) (lf 7969714097152671875092) (lf 1826911) (lf 1826911)) (lf 85763786211339) (lf 125355868979244))) (node (node (node (lf 1638537) (lf 1008916279908368438) (lf 1638537) (lf 1638537)) (node (lf 12953559213) (lf 1130494775330652172) (lf 12953559213) (lf 12953559213)) (lf 8523735147) (lf 136354072313867)) (node (node (lf 48929945346057) (lf 9371927876426256826426) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027664488512300269574) (lf 1130507971080994852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1720444884563509310) (lf 1053962166686400536)) (node (node (lf 12013854883) (lf 128656283091030) (lf 12013854883) (lf 12013854883)) (node (lf 123709085556937) (lf 6051198663690790535176) (lf 123709085556937) (lf 123709085556937)) (lf 3408183) (lf 1035951070067294236)) (node (node (lf 1958065) (lf 139654620758100) (lf 1958065) (lf 1958065)) (node (lf 1843297) (lf 8191147084731138834454) (lf 1843297) (lf 1843297)) (lf 1008892084880637963) (lf 109963377033268))) (node (node (node (lf 139275) (lf 1144014369366638646) (lf 139275) (lf 139275)) (node (lf 12819325111) (lf 1130494775867523092) (lf 12819325111) (lf 12819325111)) (lf 2023669) (lf 918820090991050776)) (node (node (lf 119859250954395) (lf 981894682815184960) (lf 119859250954395) (lf 119859250954395)) (node (lf 972891882211819656) (lf 1130500274902138922) (lf 972891882211819656) (lf 972891882211819656)) (lf 1157564758855778496) (lf 1026915283509805084)) (node (node (lf 126456052375714) (lf 139653413404798) (lf 126456052375714) (lf 126456052375714)) (node (lf 103367511432038939215151126) (lf 6493992579054663139336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522881) (lf 8043600165833586163756)) (node (node (lf 12953460909) (lf 136354744451162) (lf 12953460909) (lf 12953460909)) (node (lf 1153045214564843680) (lf 6494019616045590200356) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 105557411659787) (lf 13422460980)))) (node (node (node (node (lf 1335443) (lf 125359358738484) (lf 1335443) (lf 1335443)) (node (lf 101717107957927) (lf 1144050660498456682) (lf 101717107957927) (lf 101717107957927)) (lf 127008828350631) (lf 1144016568389681163)) (node (node (lf 12013723795) (lf 8265006138411358617658) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 1130491477735243802) (lf 141300197630113) (lf 141300197630113)) (lf 17114800375) (lf 109963645501464)) (node (node (lf 846763051944411276) (lf 8634085138372831739968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436448843) (lf 1130525564072607792) (lf 5436448843) (lf 5436448843)) (lf 3162391) (lf 8043645193033766928412)) (node (node (lf 129205167022243) (lf 1117015866581188684) (lf 129205167022243) (lf 129205167022243)) (node (lf 1126021967331803290) (lf 7453223273088327909388) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3482023) (lf 1008916279237279788))) (node (node (node (lf 11074183301) (lf 8633913996089433210934) (lf 11074183301) (lf 11074183301)) (node (lf 1414164371814629402) (lf 1103489669972656136) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9224444023324234498250) (lf 1053954470104891403)) (node (node (lf 84022336846697872777953286) (lf 1117004870256787514) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (lf 2056381) (lf 139651399532568)) (node (node (lf 87046201075363972919820304) (lf 13422477396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436465223) (lf 1130517869235929162) (lf 5436465223) (lf 5436465223)) (lf 3309867) (lf 981870486714220572)) (node (node (lf 130303739125901) (lf 1053965465221333076) (lf 130303739125901) (lf 130303739125901)) (node (lf 69825364451415) (lf 6494001592850987663380) (lf 69825364451415) (lf 69825364451415)) (lf 13421969419) (lf 981879282807259180))) (node (node (node (lf 614411) (lf 136352865108022) (lf 614411) (lf 614411)) (node (lf 35738356244535) (lf 1130512367516958732) (lf 35738356244535) (lf 35738356244535)) (lf 17114718443) (lf 126458870366219)) (node (node (lf 48930482233353) (lf 1117015865373229114) (lf 48930482233353) (lf 48930482233353)) (node (lf 15436669122) (lf 1103500666968145956) (lf 15436669122) (lf 15436669122)) (lf 141304358953151) (lf 136354475016216)) (node (node (lf 3557138469) (lf 125358956937306) (lf 3557138469) (lf 3557138469)) (node (lf 15034097864) (lf 7969660047360073564168) (lf 15034097864) (lf 15034097864)) (lf 3391803) (lf 1053967667600113692)) (node (node (lf 1564839) (lf 128658162139222) (lf 1564839) (lf 1564839)) (node (lf 53332690018337) (lf 7305676349792728727578) (lf 53332690018337) (lf 53332690018337)) (lf 136349911056395) (lf 136351656099892))) (node (node (node (lf 2214731789) (lf 9371927874227233570870) (lf 2214731789) (lf 2214731789)) (node (lf 1581121) (lf 138001058529300) (lf 1581121) (lf 1581121)) (lf 2056439) (lf 136349911056408)) (node (node (lf 18143888236565) (lf 1144024269400817728) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979639883) (lf 1130512369530224682) (lf 58829979639883) (lf 58829979639883)) (lf 3449251) (lf 125354794975260)) (node (node (lf 3288653833) (lf 981896874993287244) (lf 3288653833) (lf 3288653833)) (node (lf 53332287348761) (lf 6494001586253917896712) (lf 53332287348761) (lf 53332287348761)) (lf 3293515) (lf 7084387488397454164012)) (node (node (lf 3959857203) (lf 1144040763820064858) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 8781442902787499622436) (lf 15504023779) (lf 15504023779)) (lf 119852807651339) (lf 15436677172)))) (node (node (node (node (lf 872488965) (lf 1144037459110920244) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 1130485978969063432) (lf 135802102669479) (lf 135802102669479)) (lf 1108016365720846502) (lf 126456722620427)) (node (node (lf 1220629) (lf 918844287629230138) (lf 1220629) (lf 1220629)) (node (lf 9445602263833815416992) (lf 1130500273828397082) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17114783927) (lf 136351924568088)) (node (node (lf 4228112411) (lf 136354878455872) (lf 4228112411) (lf 4228112411)) (node (lf 5436448781) (lf 138004682702958) (lf 5436448781) (lf 5436448781)) (lf 3277083) (lf 918844285615964188)) (node (node (lf 26941055131661) (lf 1117021364139409484) (lf 26941055131661) (lf 26941055131661)) (node (lf 745549) (lf 8191120057635816423436) (lf 745549) (lf 745549)) (lf 3187075) (lf 136352865026092))) (node (node (node (lf 188423) (lf 864791189650931766) (lf 188423) (lf 188423)) (node (lf 9224227824150620029098) (lf 1103500665089097736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726117) (lf 15435726859)) (node (node (lf 1237138) (lf 126456320131130) (lf 1237138) (lf 1237138)) (node (lf 125907840344261) (lf 1130525562998865952) (lf 125907840344261) (lf 125907840344261)) (lf 2007277) (lf 136353132675096)) (node (node (lf 15033704604) (lf 15436677204) (lf 15033704604) (lf 15033704604)) (node (lf 6375989323) (lf 1130525566220091472) (lf 6375989323) (lf 6375989323)) (lf 3457325) (lf 1053928081825890332)) (node (node (lf 130303739076749) (lf 128658162139220) (lf 130303739076749) (lf 130303739076749)) (node (lf 105785658228184424664121374) (lf 8191327227616722354196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 774704900767711243) (lf 1035951071141036076))) (node (node (node (lf 81000834017446539126980612) (lf 8265060179407863906358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216705591) (lf 1130534357749841932) (lf 69823216705591) (lf 69823216705591)) (lf 909361) (lf 16644882443)) (node (node (lf 85232590831888008332066826) (lf 136354878406714) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119311039013063) (lf 1130500274633703462) (lf 119311039013063) (lf 119311039013063)) (lf 9445881521099734106302) (lf 136355146186776)) (node (node (lf 94569074278532) (lf 125359359590496) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 6493929528659879837704) (lf 14698569875) (lf 14698569875)) (lf 3211583) (lf 1117021360918183964)) (node (node (lf 1450033) (lf 136355146186838) (lf 1450033) (lf 1450033)) (node (lf 123710025179297) (lf 6125057710773940551712) (lf 123710025179297) (lf 123710025179297)) (lf 837764092583575563) (lf 1053944574500094004))) (node (node (node (lf 3288473609) (lf 9371954895824997842998) (lf 3288473609) (lf 3288473609)) (node (lf 1441187619047604256) (lf 1130534358286712852) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2056419) (lf 94563637493784)) (node (node (lf 1946378253) (lf 981890277923520576) (lf 1946378253) (lf 1946378253)) (node (lf 99740291233317385788735498) (lf 1130525563669954602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761) (lf 900819991501651996)) (node (node (lf 401445) (lf 1053954470104957004) (lf 401445) (lf 401445)) (node (lf 15034163400) (lf 8781397851398063046664) (lf 15034163400) (lf 15034163400)) (lf 3211615) (lf 8043618180232095678508)) (node (node (lf 12282388627) (lf 1053967672163516512) (lf 12282388627) (lf 12282388627)) (node (lf 15772475619) (lf 7969786164642314584102) (lf 15772475619) (lf 15772475619)) (lf 16643424267) (lf 112155823800372))))) (node (node (node (node (node (lf 286739) (lf 15301509172) (lf 286739) (lf 286739)) (node (lf 1387137825643986964) (lf 1117021365481586784) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8634112179769926238370) (lf 8191246178216592326704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 102260219002891)) (node (node (lf 1543675923) (lf 1117021362663014454) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744825) (lf 1130496975025029142) (lf 141300197744825) (lf 141300197744825)) (lf 1728691) (lf 15435464728)) (node (node (lf 88521223397525) (lf 136352327434304) (lf 88521223397525) (lf 88521223397525)) (node (lf 119860459299010) (lf 1130511270421233712) (lf 119860459299010) (lf 119860459299010)) (lf 3211535) (lf 7527109337371195686940)) (node (node (lf 10994520700901422022666) (lf 8265123241897275113548) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6376087579) (lf 8781442887394336833544) (lf 6376087579) (lf 6376087579)) (lf 3391851) (lf 864785692092792876))) (node (node (node (lf 9463472261) (lf 1144042956669141044) (lf 9463472261) (lf 9463472261)) (node (lf 12886417590) (lf 1130494775062216712) (lf 12886417590) (lf 12886417590)) (lf 61030076604459) (lf 13422477319)) (node (node (lf 83418980732527781374738436) (lf 125357748863034) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161584323) (lf 1130517866014703642) (lf 14161584323) (lf 14161584323)) (lf 1153058410180837560) (lf 13422460952)) (node (node (lf 35736342732825) (lf 112163608510540) (lf 35736342732825) (lf 35736342732825)) (node (lf 130306155323533) (lf 1130525565012131902) (lf 130306155323533) (lf 130306155323533)) (lf 3211553) (lf 126457260245020)) (node (node (lf 1351106279510458380) (lf 125358956036180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 696397) (lf 7969669061156398088212) (lf 696397) (lf 696397)) (lf 3408255) (lf 1117004869317263404))) (node (node (node (lf 1122436) (lf 109963377279030) (lf 1122436) (lf 1122436)) (node (lf 12953559227) (lf 1130491476795719692) (lf 12953559227) (lf 12953559227)) (lf 15906480301) (lf 15435743243)) (node (node (lf 48929945346069) (lf 1026940574290886714) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 1130500274499485732) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 69826438225983) (lf 128649974693912)) (node (node (lf 12013838499) (lf 123158724870230) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 6493884492663606050824) (lf 1712209) (lf 1712209)) (lf 3473717) (lf 1117012564825030684)) (node (node (lf 1450155) (lf 139653412798548) (lf 1450155) (lf 1450155)) (node (lf 139653010940122) (lf 6493992586751244533782) (lf 139653010940122) (lf 139653010940122)) (lf 85767544340491) (lf 1117021361991925804))) (node (node (node (lf 112160656171140) (lf 126456051695670) (lf 112160656171140) (lf 112160656171140)) (node (lf 140200686117051) (lf 1103472078591655956) (lf 140200686117051) (lf 140200686117051)) (lf 974899) (lf 774704900767711256)) (node (node (lf 120409073885339) (lf 918844288031883328) (lf 120409073885339) (lf 120409073885339)) (node (lf 119311039013001) (lf 1130517866820010022) (lf 119311039013001) (lf 119311039013001)) (lf 17249018081) (lf 7527046286976412385308)) (node (node (lf 1368103) (lf 16644866248) (lf 1368103) (lf 1368103)) (node (lf 52232775720983) (lf 6493974564656153624584) (lf 52232775720983) (lf 52232775720983)) (lf 3408193) (lf 136350984994860)) (node (node (lf 4362477585) (lf 1117015867520712794) (lf 4362477585) (lf 4362477585)) (node (lf 141302345375905) (lf 7305658340891777351716) (lf 141302345375905) (lf 141302345375905)) (lf 126455380279307) (lf 1053947873035026484)))) (node (node (node (node (lf 1204357) (lf 139646433132596) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578662) (lf 139654621593726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1099004218327990436) (lf 8191327250706466537534) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1053944574500093963)) (node (node (lf 10403094675) (lf 864793388674187322) (lf 10403094675) (lf 10403094675)) (node (lf 106115557105825) (lf 1130514567211335702) (lf 106115557105825) (lf 106115557105825)) (lf 8523800663) (lf 981884780365135896)) (node (node (lf 103914654638221) (lf 9371927879724791709760) (lf 103914654638221) (lf 103914654638221)) (node (lf 128657491845314) (lf 1130517867491098672) (lf 128657491845314) (lf 128657491845314)) (lf 3195157) (lf 8633913981795782049820)) (node (node (lf 102815948431523) (lf 1026943874033778764) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410684874907) (lf 6493920523659648335884) (lf 120410684874907) (lf 120410684874907)) (lf 3375473) (lf 109962706190380))) (node (node (node (lf 10000375941) (lf 8043618185729653817398) (lf 10000375941) (lf 10000375941)) (node (lf 1531963) (lf 134702523547656) (lf 1531963) (lf 1531963)) (lf 131407546245323) (lf 112155958018059)) (node (node (lf 47832447000599) (lf 918836584202731578) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 1130494776672829472) (lf 15235342531) (lf 15235342531)) (lf 2056379) (lf 15436677144)) (node (node (lf 87045020344130017658339344) (lf 1053954476413370444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1062962225558880396) (lf 1130517868967493702) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260711) (lf 8265060165114212745244)) (node (node (lf 130304007577771) (lf 1144034160575987796) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332690034775) (lf 7010501419716539875348) (lf 53332690034775) (lf 53332690034775)) (lf 94560952975371) (lf 126455380607020))) (node (node (node (lf 106507) (lf 125357748830262) (lf 106507) (lf 106507)) (node (lf 12953559197) (lf 1130496974353940492) (lf 12953559197) (lf 12953559197)) (lf 69826438324303) (lf 1144034160575987719)) (node (node (lf 18143619751945) (lf 1026943872825819194) (lf 18143619751945) (lf 18143619751945)) (node (lf 1468216364241534982) (lf 1103489671851704356) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1720444884026638398) (lf 136354072313880)) (node (node (lf 15235113123) (lf 16644636758) (lf 15235113123) (lf 15235113123)) (node (lf 123159329734856) (lf 6124985639985762959368) (lf 123159329734856) (lf 123159329734856)) (lf 3424567) (lf 8634085118581622439964)) (node (node (lf 1400999) (lf 125359358738518) (lf 1400999) (lf 1400999)) (node (lf 6510338129) (lf 7305766419586253045782) (lf 6510338129) (lf 6510338129)) (lf 125354794778635) (lf 100061195714612))) (node (node (node (lf 253963) (lf 1053942375477067830) (lf 253963) (lf 253963)) (node (lf 140200551866551) (lf 1130496974890811412) (lf 140200551866551) (lf 140200551866551)) (lf 2056437) (lf 85767544340504)) (node (node (lf 981886983818403986) (lf 125357748912192) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 972891882211803272) (lf 138001058709546) (lf 972891882211803272) (lf 972891882211803272)) (lf 3187075) (lf 109961632186396)) (node (node (lf 3288653861) (lf 136355146956906) (lf 3288653861) (lf 3288653861)) (node (lf 1777753) (lf 7305649318299359805448) (lf 1777753) (lf 1777753)) (lf 3547567) (lf 8264961094718503436332)) (node (node (lf 12886352044) (lf 1144039664308437082) (lf 12886352044) (lf 12886352044)) (node (lf 1153045214162190496) (lf 828759099465662500) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 112155286732811) (lf 13422477364)))) (node (node (node (node (lf 1597587) (lf 126458870366260) (lf 1597587) (lf 1597587)) (node (lf 105015777091751) (lf 1130480481410842632) (lf 105015777091751) (lf 105015777091751)) (lf 131407143297191) (lf 918839882200645643)) (node (node (lf 14161207443) (lf 8633941019886220738618) (lf 14161207443) (lf 14161207443)) (node (lf 9445602264933595545776) (lf 1130493676758532122) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712130791) (lf 981886979388424216)) (node (node (lf 846764701413179532) (lf 1117015865775882304) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535388921869) (lf 1103512762401538096) (lf 44535388921869) (lf 44535388921869)) (lf 3227927) (lf 8265006121918684200988)) (node (node (lf 1053944578930204834) (lf 9371954907919625748556) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1126020317460381850) (lf 6494001588452941152268) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391859) (lf 125357748748332))) (node (node (node (lf 13221666949) (lf 1116994974383554614) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371814563866) (lf 1130514566271811592) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9224444023324234498218) (lf 136353132675083)) (node (node (lf 84023517438318590189256710) (lf 981886979388637242) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 112713432342723) (lf 1130512368859136032) (lf 112713432342723) (lf 112713432342723)) (lf 2105589) (lf 112155823800344)) (node (node (lf 87046201075363972919787536) (lf 119860189937748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6376005711) (lf 1130522267282505802) (lf 6376005711) (lf 6376005711)) (lf 3375405) (lf 1008892084881096732)) (node (node (lf 97318390243469) (lf 136354475016276) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825364451407) (lf 7010510426915794632724) (lf 69825364451407) (lf 69825364451407)) (lf 112155286503435) (lf 8265123224305089069100))) (node (node (node (lf 1155085) (lf 1144024268729729078) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 1130514566540247052) (lf 69823350956091) (lf 69823350956091)) (lf 17114718439) (lf 15436906507)) (node (node (lf 1269787) (lf 9371954898024021098554) (lf 1269787) (lf 1269787)) (node (lf 114912455614661) (lf 1130534359360454692) (lf 114912455614661) (lf 114912455614661)) (lf 141304358887647) (lf 128658162139160)) (node (node (lf 29140078338053) (lf 126458468565082) (lf 29140078338053) (lf 29140078338053)) (node (lf 5839167571) (lf 5903633718300100444168) (lf 5839167571) (lf 5839167571)) (lf 3440955) (lf 136354743943196)) (node (node (lf 1958055) (lf 16644866134) (lf 1958055) (lf 1958055)) (node (lf 53332689952801) (lf 7453250302382673575962) (lf 53332689952801) (lf 53332689952801)) (lf 1144000075715018763) (lf 109963645501492))) (node (node (node (lf 3288473613) (lf 1026943872557383734) (lf 3288473613) (lf 3288473613)) (node (lf 35738356162593) (lf 1130507970007253012) (lf 35738356162593) (lf 35738356162593)) (lf 2023651) (lf 1144000075715018776)) (node (node (lf 18143888236557) (lf 918839882737614912) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979607107) (lf 1130514568553513002) (lf 58829979607107) (lf 58829979607107)) (lf 3482023) (lf 126454306603036)) (node (node (lf 401447) (lf 1008918473160163404) (lf 401447) (lf 401447)) (node (lf 53332287332377) (lf 7010510420318724866056) (lf 53332287332377) (lf 53332287332377)) (lf 3178833) (lf 900822191598682156)) (node (node (lf 3959873587) (lf 1117021365078933594) (lf 3959873587) (lf 3959873587)) (node (lf 15772459235) (lf 828759099599880230) (lf 15772459235) (lf 15772459235)) (lf 15301246987) (lf 128656283090996)))) (node (node (node (node (lf 1409359877) (lf 16644866100) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 1130488177992351752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108012517094375590) (lf 136352327270411)) (node (node (lf 29139004497941) (lf 109963645714490) (lf 29139004497941) (lf 29139004497941)) (node (lf 1597507) (lf 138001058578458) (lf 1597507) (lf 1597507)) (lf 16577781943) (lf 109964048203800)) (node (node (lf 6375596059) (lf 1117021363334103104) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082885) (lf 1130511271360757822) (lf 114912724082885) (lf 114912724082885)) (lf 3293467) (lf 109961632448540)) (node (node (lf 24741897609229) (lf 1144050658485190732) (lf 24741897609229) (lf 24741897609229)) (node (lf 745501) (lf 7453277316283856453644) (lf 745501) (lf 745501)) (lf 3219847) (lf 1144024268058640428))) (node (node (node (lf 319495) (lf 8265006136212335362102) (lf 319495) (lf 319495)) (node (lf 9224227824150620029082) (lf 1130525561388253192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906726093) (lf 128649974677515)) (node (node (lf 1491095) (lf 1053944574500307002) (lf 1491095) (lf 1491095)) (node (lf 112713432342661) (lf 1130534359092019232) (lf 112713432342661) (lf 112713432342661)) (lf 2007229) (lf 119852807913496)) (node (node (lf 15033958561) (lf 128656283091028) (lf 15033958561) (lf 15033958561)) (node (lf 7449731147) (lf 1130534362313244752) (lf 7449731147) (lf 7449731147)) (lf 3522861) (lf 136349911515164)) (node (node (lf 8707709976289488486564) (lf 16644866132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 105785658223678075989245982) (lf 6272586621870053474326) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 85765396856843) (lf 1117015864433705004))) (node (node (node (lf 95118293049477) (lf 1117004869988352054) (lf 95118293049477) (lf 95118293049477)) (node (lf 11732417495893935570974) (lf 1103464382010146836) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 7449747505) (lf 139653412798475)) (node (node (lf 85232590957989897477251082) (lf 1144040761672581178) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 114912455614601) (lf 138001058676774) (lf 114912455614601) (lf 114912455614601)) (lf 9445881521099733975230) (lf 1144042956669141016)) (node (node (lf 125355869642914) (lf 1053965471529648224) (lf 125355869642914) (lf 125355869642914)) (node (lf 119860928987282) (lf 7969669054559328321544) (lf 119860928987282) (lf 119860928987282)) (lf 3277119) (lf 9371999917527620468764)) (node (node (lf 4362477613) (lf 1144042956669141078) (lf 4362477613) (lf 4362477613)) (node (lf 141302345490641) (lf 6494001599448057430048) (lf 141302345490641) (lf 141302345490641)) (lf 918828887084204043) (lf 136351924568116))) (node (node (node (lf 5435957257) (lf 1053967669344944182) (lf 5435957257) (lf 5435957257)) (node (lf 175926222913568) (lf 1130488178931875862) (lf 175926222913568) (lf 175926222913568)) (lf 2056403) (lf 981879282806915096)) (node (node (lf 18143888187405) (lf 1008911876090396736) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 1130534359763107882) (lf 120410282221763) (lf 120410282221763)) (lf 3227913) (lf 819740899725983772)) (node (node (lf 303113) (lf 136353132740684) (lf 303113) (lf 303113)) (node (lf 16644833497) (lf 7453250292487068925960) (lf 16644833497) (lf 16644833497)) (lf 3277151) (lf 8264979109117012951084)) (node (node (lf 12550824099) (lf 136354744500320) (lf 12550824099) (lf 12550824099)) (node (lf 15504007363) (lf 7453277332776530870314) (lf 15504007363) (lf 15504007363)) (lf 139646432870411) (lf 1008918473160097844))))) (node (node (node (node (node (lf 548883) (lf 15435726900) (lf 548883) (lf 548883)) (node (lf 169328347742228) (lf 9371999954911015813216) (lf 169328347742228) (lf 169328347742228)) (node (lf 130307497435301) (lf 8191327243009885143088) (lf 130307497435301) (lf 130307497435301)) (lf 981886979388424203)) (node (node (lf 1812111379) (lf 9371999931821271629878) (lf 1812111379) (lf 1812111379)) (node (lf 141300197744801) (lf 1130500273559961622) (lf 141300197744801) (lf 141300197744801)) (lf 9224480056518695862450) (lf 128649974415384)) (node (node (lf 88521223397517) (lf 1144019866924777536) (lf 88521223397517) (lf 88521223397517)) (node (lf 128656552321218) (lf 1130512369932877872) (lf 128656552321218) (lf 128656552321218)) (lf 3244303) (lf 837755298235498524)) (node (node (lf 10994736881380117200906) (lf 1026940575498846284) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6107521051) (lf 972878683709308936) (lf 6107521051) (lf 6107521051)) (lf 3457387) (lf 8265006130714777223212))) (node (node (node (lf 10000343173) (lf 139654620758068) (lf 10000343173) (lf 10000343173)) (node (lf 136352328261814) (lf 1130496974085505032) (lf 136352328261814) (lf 136352328261814)) (lf 1630363545429098570) (lf 13422477323)) (node (node (lf 10470203538) (lf 126457260490810) (lf 10470203538) (lf 10470203538)) (node (lf 15235326147) (lf 1130525562596212762) (lf 15235326147) (lf 15235326147)) (lf 2089211) (lf 119860189937688)) (node (node (lf 53328528777241) (lf 981896882375311436) (lf 53328528777241) (lf 53328528777241)) (node (lf 1062963875027697860) (lf 1130534361105285182) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3244321) (lf 136352864895004)) (node (node (lf 1351104630041640972) (lf 126458467663956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 696349) (lf 8191029990041315360788) (lf 696349) (lf 696349)) (lf 3441023) (lf 981879282807242796))) (node (node (node (lf 13422895236) (lf 109963377295414) (lf 13422895236) (lf 13422895236)) (node (lf 12685107373) (lf 1103472078054785036) (lf 12685107373) (lf 12685107373)) (lf 1067481769849749676) (lf 125358956036107)) (node (node (lf 18143619768329) (lf 1035947773545627706) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026932878448541828) (lf 134702523777060) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1720444884563640414) (lf 16643702808)) (node (node (lf 15235063971) (lf 15302459478) (lf 15235063971) (lf 15235063971)) (node (lf 6510223437) (lf 5534689829625983565832) (lf 6510223437) (lf 6510223437)) (lf 3522869) (lf 9371927859933582409756)) (node (node (lf 1450151) (lf 136355146186836) (lf 1450151) (lf 1450151)) (node (lf 17047486687) (lf 6494001593950499291158) (lf 17047486687) (lf 17047486687)) (lf 85767678558219) (lf 9371999926323713490988))) (node (node (node (lf 112161729912964) (lf 1053942375477051446) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953575607) (lf 1130493676355878932) (lf 12953575607) (lf 12953575607)) (lf 811059) (lf 819740897712504856)) (node (node (lf 120409073868947) (lf 109964048367680) (lf 120409073868947) (lf 120409073868947)) (node (lf 972891882211819716) (lf 1130525563401519142) (lf 972891882211819716) (lf 972891882211819716)) (lf 17249018049) (lf 774704903452196892)) (node (node (lf 1324087979878400006) (lf 139653279187070) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48934106488855) (lf 7969714090555602108424) (lf 48934106488855) (lf 48934106488855)) (lf 3440961) (lf 900819992575393836)) (node (node (lf 532529) (lf 9371954915616207143002) (lf 532529) (lf 532529)) (node (lf 1153045214564909264) (lf 7969741127546529169444) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 136350984929291) (lf 136352327270452)))) (node (node (node (node (lf 1335429) (lf 1008926169741606964) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578646) (lf 136355147202666) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9003074083391570215076) (lf 136351924568071)) (node (node (lf 12013707411) (lf 864793388808405050) (lf 12013707411) (lf 12013707411)) (node (lf 106115288670369) (lf 1130525562327777302) (lf 106115288670369) (lf 106115288670369)) (lf 8523800631) (lf 1053942375476805656)) (node (node (lf 846764701413228692) (lf 1026943873228472384) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1679437) (lf 1103500667773452336) (lf 1679437) (lf 1679437)) (lf 3227925) (lf 900825489059872796)) (node (node (lf 129205167038635) (lf 1035951073288519756) (lf 129205167038635) (lf 129205167038635)) (node (lf 1126021967331868874) (lf 6272568601973985820684) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408241) (lf 109962706206764))) (node (node (node (lf 11074117765) (lf 8264979114614571089974) (lf 11074117765) (lf 11074117765)) (node (lf 34638576050203) (lf 138001058430984) (lf 34638576050203) (lf 34638576050203)) (lf 131407546245291) (lf 981896874993221643)) (node (node (lf 47832446984211) (lf 8043699252721969889338) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161633475) (lf 1130496975696117792) (lf 14161633475) (lf 14161633475)) (lf 2105595) (lf 128656283090968)) (node (node (lf 87046200935750735069642768) (lf 136353133690956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1062963875027648652) (lf 1130525565549002822) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3195179) (lf 1026932875696111644)) (node (node (lf 95119232770189) (lf 125359358738516) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825498701915) (lf 7305649324896429572116) (lf 69825498701915) (lf 69825498701915)) (lf 102258473893899) (lf 136350985257004))) (node (node (node (lf 221195) (lf 126457260458038) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 1130500272888872972) (lf 12684992669) (lf 12684992669)) (lf 140203773485287) (lf 125359358738439)) (node (node (lf 48930482233365) (lf 1035951072080560186) (lf 48930482233365) (lf 48930482233365)) (node (lf 13423403202) (lf 1130514568150859812) (lf 13423403202) (lf 13423403202)) (lf 14093884494345342271550) (lf 1144034160575987736)) (node (node (lf 1351717) (lf 139651399532630) (lf 1351717) (lf 1351717)) (node (lf 14027423944) (lf 6493920521460625080328) (lf 14027423944) (lf 14027423944)) (lf 3522871) (lf 1117015863359963164)) (node (node (lf 1564843) (lf 136354475016278) (lf 1564843) (lf 1564843)) (node (lf 6510338081) (lf 7969849206241004863510) (lf 6510338081) (lf 6510338081)) (lf 126454306406411) (lf 1008906378532012084))) (node (node (node (lf 9961593097067841011718) (lf 8265123229802647207990) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 17114325175) (lf 1103478675661520916) (lf 17114325175) (lf 17114325175)) (lf 2007267) (lf 126454306406424)) (node (node (lf 119859250946194) (lf 126457260539968) (lf 119859250946194) (lf 119859250946194)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (lf 3252619) (lf 85767544537116)) (node (node (lf 2617548809) (lf 1144042961635360874) (lf 2617548809) (lf 2617548809)) (node (lf 53332287348821) (lf 7969732104954111623176) (lf 53332287348821) (lf 53332287348821)) (lf 3227975) (lf 8633895976193365557292)) (node (node (lf 1466419) (lf 1053968771272491098) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 7305703376888051138596) (lf 1859683) (lf 1859683)) (lf 5637570571) (lf 119860189937716)))) (node (node (node (node (lf 1597603) (lf 1053965465221333044) (lf 1597603) (lf 1597603)) (node (lf 105015777091735) (lf 1103463281693196296) (lf 105015777091735) (lf 105015777091735)) (lf 135805189808295) (lf 105558753935371)) (node (node (lf 12013756563) (lf 1116998273186922554) (lf 12013756563) (lf 12013756563)) (node (lf 9445602264933595545760) (lf 1130494776270176282) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712130743) (lf 126456319918104)) (node (node (lf 2214846487) (lf 9371954901322555981888) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 1130534360165761072) (lf 42336231399437) (lf 42336231399437)) (lf 3277079) (lf 8633941003393546321948)) (node (node (lf 1417261) (lf 136354744336460) (lf 1417261) (lf 1417261)) (node (lf 794715) (lf 7305676342096147333132) (lf 794715) (lf 794715)) (lf 3252619) (lf 126457260376108))) (node (node (node (lf 13221798021) (lf 9371783759039157452854) (lf 13221798021) (lf 13221798021)) (node (lf 1414162721943142426) (lf 1103496267042521096) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9224444023324234301610) (lf 119852807913483)) (node (node (lf 84023517546408279781031942) (lf 1008908577555513402) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907571876035) (lf 1130514567882424352) (lf 125907571876035) (lf 125907571876035)) (lf 2105581) (lf 981896874993221656)) (node (node (lf 123708011454621) (lf 123158724870228) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449747535) (lf 1130525565817438282) (lf 7449747535) (lf 7449747535)) (lf 3391789) (lf 125354795237404)) (node (node (lf 130304007577741) (lf 1144037459110920276) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825364418639) (lf 7453250299084138692628) (lf 69825364418639) (lf 69825364418639)) (lf 5637341195) (lf 1026940573351362604))) (node (node (node (lf 42334217805837) (lf 918834385179476022) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356211743) (lf 1130517865075179532) (lf 35738356211743) (lf 35738356211743)) (lf 139654017663206) (lf 16644866059)) (node (node (lf 50031738724379) (lf 136354744188986) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502125765) (lf 1130496976098770982) (lf 119310502125765) (lf 119310502125765)) (lf 141304358756543) (lf 16644866072)) (node (node (lf 125905692565667) (lf 136354073215066) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 6051207670890045292552) (lf 6107619411) (lf 6107619411)) (lf 3473723) (lf 1053968767111741468)) (node (node (lf 1958079) (lf 16644882518) (lf 1958079) (lf 1958079)) (node (lf 6510223393) (lf 7969759136447480545306) (lf 6510223393) (lf 6510223393)) (lf 94561490010123) (lf 102260219002932))) (node (node (node (lf 5435957261) (lf 1035951071812124726) (lf 5435957261) (lf 5435957261)) (node (lf 175926223028272) (lf 1130514567077117972) (lf 175926223028272) (lf 175926223028272)) (lf 2023635) (lf 94561490010136)) (node (node (lf 2214830107) (lf 8265060184905422045248) (lf 2214830107) (lf 2214830107)) (node (lf 99739700883462732043010058) (lf 1130517867088445482) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3547567) (lf 1053928081825628188)) (node (node (lf 319497) (lf 125358016462924) (lf 319497) (lf 319497)) (node (lf 136904298930377) (lf 7305658325498614562824) (lf 136904298930377) (lf 136904298930377)) (lf 3539285) (lf 7527109346167288709164)) (node (node (lf 12550856883) (lf 1144050659424714842) (lf 12550856883) (lf 12550856883)) (node (lf 15369789635) (lf 7010555472807673069606) (lf 15369789635) (lf 15369789635)) (lf 15435464715) (lf 16644636724)))) (node (node (node (node (lf 1409392645) (lf 128658296356916) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925142) (lf 1130491476527284232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870067985174806694) (lf 1144019866924613639)) (node (node (lf 46731190542357) (lf 109963645730874) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 1130507970409906202) (lf 5033746499) (lf 5033746499)) (lf 1153058410315284696) (lf 1053947873035026456)) (node (node (lf 4228112407) (lf 9371999937318829768768) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 1130512370872401982) (lf 114912724082829) (lf 114912724082829)) (lf 3326235) (lf 109961632464924)) (node (node (lf 26941055082509) (lf 15435743316) (lf 26941055082509) (lf 26941055082509)) (node (lf 794709) (lf 5903633724897170210836) (lf 794709) (lf 794709)) (lf 3416479) (lf 918828887621337132))) (node (node (node (lf 581639) (lf 8633941017687197483062) (lf 581639) (lf 581639)) (node (lf 9224227824150619963546) (lf 1130534357481406472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906726061) (lf 16643686411)) (node (node (lf 12215050386) (lf 136351924781114) (lf 12215050386) (lf 12215050386)) (node (lf 125907571875973) (lf 1130494776941264932) (lf 125907571875973) (lf 125907571875973)) (lf 1941693) (lf 15435726872)) (node (node (lf 2886000675) (lf 16644636756) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 1130534363252768862) (lf 6375989319) (lf 6375989319)) (lf 3375413) (lf 1144000075715477532)) (node (node (lf 8707709976289488486540) (lf 139653278580820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140202833862875) (lf 828750302432985110) (lf 140202833862875) (lf 140202833862875)) (lf 837755296490422283) (lf 9371954890327439704108))) (node (node (node (lf 112710479093893) (lf 981884780365381686) (lf 112710479093893) (lf 112710479093893)) (node (lf 11732696719620923899934) (lf 1130485979774369812) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 663601) (lf 136355146186759)) (node (node (lf 85232590957989897410068490) (lf 1117021362931449914) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 119310502125705) (lf 1130507971215212582) (lf 119310502125705) (lf 119310502125705)) (lf 17249067257) (lf 139654620758040)) (node (node (lf 1026915284114751620) (lf 136354475868256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 6272586614173472079880) (lf 48933972254741) (lf 48933972254741)) (lf 3309887) (lf 109962705928236)) (node (node (lf 3288702993) (lf 1026943874973302874) (lf 3288702993) (lf 3288702993)) (node (lf 123710025113761) (lf 7453250305681208459296) (lf 123710025113761) (lf 123710025113761)) (lf 94563637493771) (lf 109964048203828))) (node (node (node (lf 3288604689) (lf 136354744156214) (lf 3288604689) (lf 3288604689)) (node (lf 106115691421881) (lf 1130491477466808342) (lf 106115691421881) (lf 106115691421881)) (lf 2056371) (lf 1053936877918584856)) (node (node (lf 2214830101) (lf 125357211156544) (lf 2214830101) (lf 2214830101)) (node (lf 129206375243971) (lf 134702523875376) (lf 129206375243971) (lf 129206375243971)) (lf 3178765) (lf 8264961085922410414108)) (node (node (lf 401417) (lf 1144026463994544204) (lf 401417) (lf 401417)) (node (lf 16644776136) (lf 7010555456314998652936) (lf 16644776136) (lf 16644776136)) (lf 3318163) (lf 8633913990591875072044)) (node (node (lf 12550824083) (lf 1144039664711090272) (lf 12550824083) (lf 12550824083)) (node (lf 15504007331) (lf 7969786166841337839658) (lf 15504007331) (lf 15504007331)) (lf 1053942375476805639) (lf 136353132675124))))))
set_option maxRecDepth 524288 in
private def p19412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129c44384ad02c603ac09b8879075e0f145474c9590fa13b425384a9110e12ac438883f198e12b450e80eb026e21e41d783c3147931963e880a310cd21f6254804518a621f2545c9dd096612ac2568a9314c6058c53f8a8b143e0114076c00d004a04540764a8b8952030c34749dd99562a2a436c4a7095221b412d89dc9603162c2844a8b8aa213b441f8cc718ca29f436c8a8b15bb31ec50e4a8b818e2a74549828f13a705fc54d46d9894e12a4347825b0db9154625484ad095623241cc88bc89db12a4256855109da2a2c54f8b19195629d434c822501821b641478ab28db312a425687db096612bc2588b030532333c6398acb0386054c3bf44ed83a6072436c84ed15ba2c040b68ac88db3129c256855109521f6c13886d913a6332434c49d3895212b42598a9d14c20a0c087870d014622f236cccab153a1b645dd8a9a8db3129c256828104e1154625486d90fa212a436c846d08f612c40f982330aa2168c29f8201029e102c43e46d9999a12a40fa89d3029e1b6464a87e48db3274c36c8b1909db31a454e81c9189e31cc009800d09da056a36cc47b08e612a466a828103a6075c6548cab1992106c36c4ca999522a6a66ac9d3153e333c581828f13d312ac25680ef01d612cc009800d011a27a40ad4ccf896612ac25784b1095a076c14c80ef18e6004c006815b008a06fc5188173039a2b7a4f4c1b50229274e66781f5046615642b685a9189611b423d84b1081612ac25489e90766274a664c163096612ac25682830502313c075800d022a075c0228055199232bc6548a2a999329fc66480cd1435334e50e8cd180520112667c1f5046615442d1853f094e12a441286dd040602844e44ccd999e07d466646c58956129c25486dd0d960ecc3624ccf89521f440f98ccd846615442d185631997079c13b4c4998921542545ca9f02c62a2a664ccc902c6085c05c808b14c1332653e8cab14bd2a2654481631539330e0f9820291c312a425688de907f09cc25484ad107e330c4704cc7895212b441f88948f8f129c25484ad0f8e1dfa662ca97153e11fc23984a9095a29f4110820b107e20ca48fc28115391f1e3e3825b0edd20fe25384a9107e094c12d891e907f129c254888704aa20fa27cc27709f21542661c2591065330609b8298997f12341d884ca997b07cc1004cbb96420cf45934cb9895212b40ca8cb78026313a65ac181051e31cc0cf8a4f033a2b12659c4ab095a023408480ec996307d412d8232995f031c0618a6318e62902656ca99084a2a8a610cc211439326e19f833b19352afe0bc8abe9957023462740f3995632b452080f3148532b607e80f514c132ae5318a9301f229125ddc1d7195129260f98c948a5b2eec01e852d02cd067e0cf8a49149932a622d8c70994f12ac2548af518662bca652c0c30165328e03d8075142932860b681731445067e0cf819b1581327e29384fd8b2e13f264ec4ab09520cf41a08c9b95c630cc57040b7807601bc63c80b6993312ac253836907922b9a64bc08100dd32561008c470465324e2d1855094a712ac2548c330612294c18f8b2c992301fc03d8a1e991f0f2457d4a49833229222a0c5410401323609b829a91bb12b425484a711ba112c46c4c8b808e32262598025004e044a643c33d06822caa277c4ef0a0e01ba630c4ab09523182642c4ab094e0f22641cc731561320625584a9067a0d0463fcb0918662c1a63ecc33165d31ee013804498f314542cb850697772eec0594c7782fe117451c4c75809e014454c4c5b8216316a62fcc5f09f531c60e985248a9f12b42538281042a09c2292c52515aa31c4574816f18aa28fa292cc710a9e06d42928b1698e7041c6354c718a9e31be0e484ec8aeb167428c44ed896612c40e781be875b0ccc01f811d00de140c28384ed09de15d42b78349075a0b2a636c523025d31ae25684ab01d531a625984af095a129c13881c90535319e0b98ae898cb022c05c454f839e2bf42a781c9162e066456a819b14b614960e98ae9005e05cc0228a3e8a1b14942ce850c98c30c7c1844c55804a01122c2c59f0b09058e25684ab18c105760ae800f02c5153e62a854e98c70f2459f4c61812203ba62fc59b0a05317607880f301ea29ec52d8c5b805a018a62cc4ab09520cfc19d8c57966230cc59c4c5583a607245748b1702e628fc2c8cc53008913d627a859098a712c423d846d005200ac2074c518022005c0ad4c4f895a12ac077454f89561edc1cc87aa89ef13dc2a74c47988e1542626c59f0a81128e24b848909ce088c25144f989f2158a625c48f0995312627c856304f115262b185438b461522279c54304f213cc2b345a18b42311e2d1853e988b1ee41cf87aa988702b41074c41894e124c26d4c3f89e615341074c3d8b32150a202c013002a101261dc47b08de305a61cc4df094130de0a28143186130d611e81cf186130ce154830c894b13942524241895a091c1204c31895a0902617c4a709c630b612584c09777162c28b4bb985ca011a5d3cbbb174e0d9c5dc4c2b89ce1292614c2e3008d309e1bb84a4984b122425248e1894e12a425688e09847166c2ba43e587ca1302610ca35071228f260fc3df07893076170804698370b741674c19849e130260bc24d098111f623e8471182b11142604c138b461682608c1f504a608c2607c1e30345) (ReplayFast.packedGroup 6 0x31c4593486d88ba2baa02dc01b00b50eb61d681cb03aa2c4c277c17315cd0eb61d681d503960e2408e804f095612a45558c3318c20c3414e8ae1155a00e419f84ef10d92b8603d8071149d21b601c886c95bb2bac564c17315ad2aae0ea81cb15550eb60ea81cb071212ac2548aab18660c24186830f053a0eb455acae502e62c321d6c3ad155b2b840b98b0695572c2454ec17315c52a560cd8772875b013c03e83ac9527074457a4a8b967e0da45484a8994b2318459d4a5395222c9c044822f01bd0cde5988ab5123e0cdc07a8a529503002417d434d8a12162c2be85050b3a15c45778af3194e2abc57d8afd05ee131418783bb07960f541e98af715f20b6c1a6475d898a1d7253fcabd164e3174117819701be00140c24a798956129c5778aaf15f62bf426283bb024e1b3a539ca8f07122a32533c4ab0952315a531c4ab09522c7c5928c3307122c82520cc750956129c2568a631196037c0448a4094c71b641178a8515f613141b483bc94c30c3c1844a5f8186010a524c0c3016928765478a7914b2022407c80d893d303ac3a3ccad15510bee21282fa85eb12ac25384c507121d1a0c3c0f50e05002611780070012037c17a818693bb06643c149d398662cda48fcc8716620ce459c488f8a0601ba3b9c275045e1dca443c22f118521f66198b1e90e331f459b486d8ade0b320d5c1ab02de2a5241fc4ab094e2bbc57a84c5071227ca412c0390599165657681ab159111a62cf859508d11f961d9888e8fb70a84161425d845e09723e3cafd03562b523b7c03900851d762128b368ea7006c00e8a4b196629aa380c4ab0952326a37bc34318b11b7655781ab155514ce581820b150d142e28581850afe14ca36cc6d9155106ae0a181aa8db308bc57e46d5828606fa360c1c515ad1a7e01781af0cff050c0ad434980de0d246118502842f2bac1178b02835712a425681ab032903ae098808b01d619fc10b4687960201ba33fc163096611fc23984b118e631bc34f45418b3e1502338cc4f011a0452075c6c102fa2b24045816302fa1b045408217095612b4075810514ce030c0458cb9158212a4343867f196a19c2360c08b0d8232dc0ad46c583ba09f2360c4ab095a0034077469f844207340e381be8d33095413b454f896612c410fc1c3038a070210bc131043e153c111808b0952085c36d45ff8b4a154e2cf85528a9f022c0b184b3095612b465580eb022a01542a78caf14be033453f454f88e611b425784a909421b6a10fc08b0952085c2a7869f043e09dc0bc86710d0d087e25484ad0d32129c36e85650ad6167c2b685530b5208cc23286c50995085e0b184ab095a087c06680c7042e297a10fc163095612b453f80c314c6085e04680ee8117085c5308add13a6085c5308c7b143a17fc48f85ff026211fc23984a9011629f410f8223051e2a4c06386da8117085c530808b017517fe2ff868f0262086454e45ff8392071c662454f894e12a425685fe89db0a8416743af806602a210bca9d0a9e2a5466983af09da04c425384a9095a1f6c41287e50d0e09540618a9f042e29f21d7ca9d0d820ebc50e46c18a9e13b40988671018629f410c868f82ee2a5a338c4a7095212b436e86990d3e154612a8a488a9f13b409884a7095212b42a88a9d075e28740bc816f15362a5c2a78219153e29f406185ff8dba1a6412a869e875f12a41d78591991201122a8c4ed0262129c25484ad0fb620943f28a9d04aa2a7c10a8171152d13b609884a9153a088c4118551143a2a7404d8591013a13b454a85ff02f62a6a2ffc4b309520a3c087804518a61d4a276c55109da28722c8c551143a12a42c886d489db13b4022455182622a7411184a90db6030c0668a7d152608641478513952e05cc54d44ed813612cc254802f02260ebc3438809013e1bda1d7c3af013a028439d43af8d82028c338413189660ebc09189dd0262043c25484a70aa213b4289825b0eba2a2c530451389660ebc09189dd0262043c53084a918ca1c02098c4b309da0ebc09189dd0aa212ac25687c70ede03ac08a805502621b6443e8caf143104c63478c4f010612ac25680eb01e213b42a889dd075e1dbc25487c70bfe20fc08c84a7018202cc289859b0a4604c43e8c3cb07851a3e276855113ba0ebc3b787c709521f4453c80c10d1d1f4625584a910e2129c44383b310d91dbe3e381230ede12bc259883f198e094409189e905311dbe2548163095e12cc41f8cc704a20a6454087d102a607ac3b74a41951e131454847c782c61f1c25784b3107e331c12881230532071c54189e902e22a023e3c20b0952129c12d87c714d6030436e47c7895e12cc41f8cc704a2048c0e38298875f13b441f8cc704a212cc25783af0f8e0a64549816314fe082c0e38aac8f8f2774276883f198e12cc2588a8914c2058c6398a5f1482082c5398a6b051e073453887c714d92a262a884ed107e331c64a8163189e31cc00680450db232a41478a2f01862a22654cca9143605fc5434ca9896612c4061820b142a28ac51281cd144e1f1e0df819b0f8d325627685510db202f443680ad14f92a2e41280a313910ebe1d78a8a98bf317c02143af895212ac43884a7110e2774276883f198e12b464a8a6101d604dc43c83af078a29e264ac4ed0aa21b6464a883f198e030c65480bd14f932a625484ab10e2)) (q (ReplayFast.packedGroup 6 0x1607d80690dee001425584a919762aac5928c330682015a034c1d5190a0ce42778068867303ec03481730e01061e0cd877a80d307540008b0302ce03ec0c382f9067601a20c3c0fb000a000419c833f1612061c589416781f600040b386f7042e11741a0833d190a12ac254887088bb2bf40e68c66868f03ec37b8005095612a459e8b3b06820cf402b8c331665085e6408b1682cf03ec0e88aef02ce329c19d8c8515f5059e19f81670a562bea07dc17f00020bdc000805b009e00e4581811b042e2c5c03785050b3a1464297857101f60be41a381cd15022baa1a3cb03162e016c6428b13098a12ac253847b08e6106c4f940fb80022c0c08d821700b60d1c0e680fa868f3214463421780022c0c08d81d101f7085c575400581f6001219bc22f041620b217cc4ab095231fa002c595000a074c292845d0002001417bc1d30eb901a66428b12800b01a422e859505ee0734027803900d221f408d806f0a0a1674297851901aa001217bc0690b2a274a002cafd0db20012034c0010b2a0cdc02d84ab09522c0c5838b1705f230cc0e68b09190a2c4c08d804f007201bc284858b0afa14142ce85710b2a016c26283bb068e01a417b475d82ee2b6a19bc05b095611ec23984a709520b242ca833703a62ab429243378956129c19b859513de073402d80010eb927be000859500b612ac25383c9118e274e22e8c66918f0b24239847b083e12ac2538b03162e2ad4589459583ae075425584a7066e013c01c88c700de14142ce85190a5e085c002822f02e62b7a10bc04f0072000403785050b3a14640c0805b042e037c04180890b29231e46381d11591231e000888783a22baa3aec2f9009e00e403785050b3a1464297875d000a08bc43ec45d1555001602d804f01be00140f0818485f312ac25384a9095a085c17c8b168ebb2bac22e8afc8e432c4c1b48a868dbb2c0c1a88b16875b0eb457e459581762a1a1c2c173160500060e3800086a312ac25384ad045e131446543378792049a17cc8c90896232a093c11b023a2c9207dc333190a049a000c1c900b612ac254800101f6072c65d804310f903ee00084ab094e03ec1e48b2481f7000402d804f007212ac254811d03962aac03785050b3a14642b88043163e30cc59081c515de109417d82f9000e0ea406d4043955612ac23d8473094e12a41648aac8003016c25584a700020f2402140578956129c1e2805b01aa12cc254891f165a0c246308c1f0696044419b8720808712ac25481cb0dee2cfc1a0833d13a62bb2000cc8500b612ac25384ad0396010c08d804f007200040e5806f0a12162c2be85050b3a15c402d84ab094e12a425680fb059230cc02b8351045e23243ae88ca86a30b244128351038a329a1a8c11b0396016c26283bb038a2bdc1e5805b009e01a417b830f06a1037607a82f480d311ec239829d08360b4a02bc11b009e00e403785050b3a15c4297851900b60e14533822f027e002417b80dd030a0c3c02b80f1032e01a452d40fb80b612ac23d8473094e12a420f89ef0a0a167429785190236016c0278385045e04fc06e80df030a29fc043819714f603ec62d8a5a87a308bc00480dd07520bda000cc8500010a7e11788c680030a7c0938001062305dc56f4127895612a419a833110e1000614f805b0956129c25681cb15da0004021cae715d21314465822f0d810006027811b007201bc25484ab186614142ce85710a32046c02d804f094e12b40008043045e232c06e80f1024e0bec5204127910e1b7458d4043895614242c5857d0a0a16742b8811b00b6013c2538385104a13141dd895907a207146538af905ee0b5c1888af0800314142ce85190a06166c27d811b00b6013c01c8001000e010c06f80db02de08bc0788595070a1b740934aed895611ec23984a7165e2cc420f8ab49483131459b4825838a2bea36ec28f0271049e1a284ab094e12bc25483eb0dba049c4f3844b13c50a7e02d84ab08f611cc25384a90592072c20f829f13de2aaa14fc1cb0666016c02780d5007212ac254811b00de1414284859d0b1614642be829f061a00540e280bb14810a7e28385970ade11cc164847b083e0ccc02d88250956129c14f8b3716722ad626289f2910f0d1425783eb00b612ac2568b3f157a0e141ea8886955b107c4f7c9f3089627ba549c1c515dd02d60378c7901692a2625584a90619298625584a71562307c586486d8956129c4368c1f038a2aba436c1c515ed1f1e0e28afc830f12ac25484a7078a0c24117818104a212cc25784b1095a072c55a8c61183e0d2c0df8299030e1dd40f1888a830f12cc06a8111095a293c0c38ab08e1f09d444a405b990a016a295c4ab0952129c1e2830905de094406a84b3095e329c1a0833315fa2bdc6308c1f0696293408881cb155e0a6407a8aeb04ea1c3a1d6c86d15ed0e1657e81cd15d205bc3e3416786722a4a02dc3ad070a2ab4593805b164a29840e48aec80b7059c027811b00b5059e038807d1511016e59f84a9095630cc5978341007201bc281859b09fe059c589845d1676318402d8a5882cf12a42558c33167e2cbc1a0803900de141c2cb852b038e00e4573813f02ce082410580bd151d2c9e1c28afb039a2b9c0e28aed82e62c4a572c47b08e612a4256841f11b12ab61c28387166d29860e98ae680b7066c530805a9557) (ReplayFast.packedGroup 6 0x10941058ae881f701ec25584a707920e24539820b15cd01ee11784ab094e12a4256882d10660e242128c628087001c0e5808b08e6000423d84a9095a107c03d8043146101ee23981cb08f6107c003808b08fe010411084ad045e01ec5718a8d041620c203dc007039601ec04540eb898a21ca02dc47f08e6088400084ab095a289450d8a3118420cda020c0070396022c020805a816f2c9455984ab095e12a41f58b2307aa278a05ac5910271010e5908b1f1556010c21288d901ae16443ab40b3898a01f203dc4ab094e0f2411780b308e611ec20f8b3f071201ea045c747011502ce2128ae480f712ac256829e80b7000425584a9095a28c451a8a3f045e10944648c851841010605d800d008900e62b8852f0a320e2400083d11461001e63a80010956129c5138af515ae00f40e58afd067a001c02d806f008200045138a99095e2bec01c80450096322416e82df07ce04ea02dc4ab094e14242c5857d191e00045138af515fa0cf454c8aef0956129c262838900720eec1de86cf07960dcc09d8af905be322a020cc1f00822bda01ccafd08f611cc02d400795ea072c57e833d15ae00f40008a27153231d4557800700de01cc01c4069804a0122003c4ab094e0f24284858b0afa14142ce851915fa0cf45778afb071229e406d80fb000e0d3202dc41f107d010603b803998aa2932002c58b0a21000600281d3000212ac25484ad016a13ba000c00503a600040758039000a073c0eb81ab18e22b742128a9c80730724002c001095612a42568005153e03bc00a816700020014075803915be0734577842503aa2aaa01cc041070a001602080010956129c02d8069039a075400284a9095630cc00084ad016612a425584ad016e02d400080390956129c54d8a7d18ea2aa403d834100de141c2cb856f15120a74165836907922a9a05bca89002a02ea034c04100d2016a05ac0ef00e30054186406980022a2400a8c4f0a25016e00080eb0a2e016c0e6852502c60ce428b805b039a149425584ad01de023402082cd02c600e42538069151a29dc57a801d01860144038806f0dee01f61e48b3680e300e462f40698a2e016c0e68525095612b4077808d00820b340b18039094e014c034806f06760cf46314069800203ac0e683110072140c2cd84fb00d210941a38a6c80d3140c2cd84fb0072113202dc0010956129c002804100b601a454e82f880d3145c020807d00d206040388217067a1172038ccb9032e014c25584ad01de02340418c6b01e20b340b1803900de140c283859b0b2e13fc28a807102e61d4c02c8a4b035e2afa038c039150e29c417b8ada80d301c4642806880b7145c020800101d602dc0e6852502c60b3419c8c850a4a12ac25680ef011a020c0b182c9123e00040758039016a014c03785070b2e1454188805b084a2a2c5248a7a80b700e4536805b15f50c461888a90816b00e457a8a8d14ee2cdc02880c306d202d20d5cb0915d6109458b40b7867e12ac25383c90a2e010403e8163059a12ac25680ef01060234164891f007214ac03785070b2e14540d58517008201f40b184ab095a03bc04182cd0592247c0b980b68a5711cc164847b083e014c5468b3706d2191205bcb090a662a1c3908053016d145e0ea804102ee05fc56d44ef80021a3a19fc0010956129c002c3c900090b3603c807b19062b820d5ca8314d63264524407d8002144a020c00101d612ac25484ad0396010454f8aab01de005403e842502cf0c34590407d952601060e38001095612a4256804100fa30cc059c30d15420054077407d8082072c25584a703560f240e284ab095a03bc046808302c6000401c800500d201c4653807d15c501c625584ad01de02340418163000203ac01c8053067a109456b8a6d150a030c10580b30a2e162c284806f00f201c45578c73149901a60008005095612b4077808d0106058c01c8afd167e0cfc02886f70a2e162c284816700dd010625584a7079211cc0e5847b0592107c00080390956129c254800500d20c3400a829d189e2aa45538341098a0b3432e856f0b2e141c037807100823184521406988e6072c23d82c9083e0004075847f094e247c29581630442071403480510a5a109459b8a8d098a13ba296c4ab095a03bc0418163000200145488a8b15d2082c05b816780f201c40b3452b838a149600089e889df0da44ec406988e611ec164841f00d22bea0d5c00101d62aa454b81ab1959113653d8347803a297a19fc039152229ec17b8ae88673047c5488a8d0623109454242f78416329203eca8d00fa29da0b3cabd18e6296a03ec13f0416030c2964069894e2bf456b8a85098a082c441405b86d22922020c00100f201c403e8ab914ae31cc5524005823e04845478163154d0006000807b000a0bdc0e48005800201f403d807900b601a4020800514c21b745894005838e0c440028041800201ec0208aeb039a1d72020c05b000201f403480790956129c3e3886d1526059c0e68afb098a0104367416782ee1b0207dc4ab08f611cc25382c9083e27cc262882480d3072c000807b110e2c0c002c22f0002016c25584ad00821a52000c00101f600140348c7103a6085c0b98c9c80d3075c002c0fb0002016c25984ab094e12bc25484ad02ce01a437b8217068e001411788c91196113459f8c1f05322af402bc2751121))) (q (q (ReplayFast.packedGroup 6 0x11ec2398c1d0832102402388dd096612c40df84ad162e2af40cf8772808f05040af403f895e12cc14c81cd15d62bf45578275007e0b740348aaf096612ac08880f5149900fe0e68aeb155e09d40408afb00fe0cf408d8c750956129c579803f00de140c2cd85230166011c1e140b395d62abc01f827501022bec25984ab094e04443e880ea810312ac25383890101021e198833d167901f60038039095e12cc14c805b039a01d41d6822f00ca011203ac1d5000d019625584b1095212b40138025191200ac079832d0e121c34178870480b707340008a2b03aa01d2020c02b008900e60e38007800e00e454b8175153500e601c80070081015e555845b160501060208ade805300a4024404182ea2c0a01ecc1f18ed00e6003805b00ca00e425584a7183e015c0ec80b718ee315466884b3096212a425680408073016c0038001007228d459c8b37098a035c0008a3519a202ca01cc03d00ca016c003800100ae01f401c8087147a035e25484ad19a2035c0224087867a046c1c484c5016a013c00080df027204f4078810b079628641dd80870b02036c2b0851e81bf12ac253864d194601bc09e85090796162c2be83ba810700045138c2106a228f203ec0b70105015e0008a3f00fa2c5a01ec007000200f451a8ae31612334402b40b3959e2c2425984a7096212b457a81bd045e277201ec00704e6016c00084ab094e00e406f803d144a2b9c1c484c50c9a3154059403d81be02dc139803d0166315434f8ca081670cf405b811b009e12cc25884a9095a02cc6688041838601040ca40b3800228f465184c500de14242c5855d04be082405e80b281bf02dc0008a3f00fb334403e40b7800212a42568a2b19a202dc06bc00f004a153c0ca40b7800201145154083800228ac5758127016d01f606f8ae880f712ac25484ad112222541c48425167d019625784b3000e0a6402d84ab094e01945718b09156e00f413a807f00fa000451a8ab71672046c02784ab094e12b437b84c500de243444c850301ae166c38c8523191204cc1ea83d316662ee459a4065800e016c0418c8500f5011e1e58025026603c4032834b008d037e0b68ad480f712bc25980070532016c03d8c55000212ac2538a3f143e308451e827501031314486407b895e12cc14c84a7022201ec13a808101be00f430f84c515cd01ee259811100f62af455d82f518f603ca040c4ab04ea037c19e808114b203d607a83870e25037e2558b3f14b60e2407a871280f7000451f8a1f00f628f2041c4af09660a6425584a715b62ac410b8b17007a02041e48b128103046c02784ab094e0e24262890d0d9e04ac09483bb00de2c042be4075800212a42568a3f144e287c212822f0e1d016e0e8803880af05b4567404385ba012201cc0070236013c0008039146a2b8c57a803d027e08bc0218c5515ea2c240008a35096612ac25384b1095a06fc52a819b00ea1dec0c287830a5e1674282806f076a2cdc60f8b3306560ccc3bb8b2b06321dd416c8b2880872bd41178b09096612ac25384af05322adc13a83c9095612b444884a711321f9459b4039800e12ac253804300ae307c07d81270102315411784ab094e307c08d804f000212b4512805b184228f401e813f067600e42ce85050ab601bc04181e51121020e117811b009e09cc12e82090172020c06f851b0b1614c40ef8184810308bc003811b009e12cc25584b1095212b40df813b0102066c03a877b0bb21dfc1c482f315ce01bc09f850a8277000425584ad1842061c50a4127845e12ac2538c1f000212cc25884ad14562c4c1c48cd1037a2b143bd819d149e009462d8c1d177229c45828b1106be22d207dc4ab094e307c08d8001144e2bac56b8afb007a0cec1c48c550002289c25584a7183e2bec0278a4d00ea01bc284858b0afa164409d83cb07c60ee457c836506c62a1457980bb002a306a02bc4ab094e0f2402b40eb8236013c25584a915d6293455780f500ea09d409987170e2614a4179868681bb14240374057895e12cc003829900ae315425984b1095a06fc08880dd045e03ac07d838915762a5452c40fb895612b4448877b04ea066c52240eb895612b45588a4f162603d41c4870881bb12ac5758a4d155e2bec07a827507121c4a02bc001095612b45138a2b143e308411780568087001c0218c85016d03661988c96816f315425984ab096212b40df832b016e08bc04080d9161a2cec0cd83890ef5020625984b1037e12ac2568a4f14b20e24040877a81b312ac25683150eee22bc0cd8389162502de25984b1037e12ac5758a4d15f62bdc1c483150f420206668819e8087046c0278001144a28e45138a2b007a0204198822f027e01bc282859d0a3214bc0c281970336066450a8a23005e010c62d8a1900c6021c07880d8808708bc25584a70792010a059c0010956129c5128a1b147e308451e820b01d501ee06e8a14808712bc1f58001095612b46108a3d1472287c1ea88c2800f07140034041801e0112003c0070396022c6428126800f000425584a70082072c0458007008601ec5188b211556109458c80b30792000451882c9095612a453180b705ba01240138025191203cc3a140b3851e02d203dc47f08e6088425584a7095a08bc03d8ae3151a2ce410580b3106d01ee117847f08e6088425584a9095a01ec07d88c90622) (ReplayFast.packedGroup 6 0x31c0668ba289e32ea40618bbe85eb12b417a44ef84b2312c26ec27709b7057c2d442ef849e0bba26cc0e5021d12d6626820289672d8c0ba8b64895f05dc0bf8bdc894b2d3c0bb8bb28253124c09444a187e6107224fc49b020911fe12484c088db00d4163445d806602ca226c0bb04410bce12282f288732ebc5d88367174110de2568245098110d62748c2c88670b4c1744425897e12dc660441183ae31c2207c4bf081b0444087802d00cd102e180832c88130fcc05c4387823602e401b8386837f093c2228061037d0afe15b82bf00310f9e24a83e389ce020a102cc4d04090f561a583ec87a7112426443d18916110c26043c383e2080a1dec491188504ee09d8576877704c42ab43b58aa6152a1d6cc3f0b4d0e560188066842f12e425a84af03fa121c0a68c308047008c10b4393887a042a1c8c03700310e3e27080f8817f024405f438988520d36128818100f50bde61e856685e709840fb807a85df018408a40ab89ce1302053c0ab001a029a16cc44b09910b361a682ef0cb60bcc24484ab05b20b3426042d9809a014432a844305b217942c4813905ed0bce0278051049217dc30581f3046e155c01282f2859b1394166432180620c841c3c2a305850e16079847502350d4609183e8869b173c1d3863a868f095411a4339809a014417842d985b21974029805108760ce21a0c06101ca044a19fc1f104b2083a152c481023602e401b82a505850cf62aa8c3d19850cee0c782408673196419bc44b08550cce1fa8086866304dc14b432584a203ea18bc30101ad0c5607280ec86230fe400c42fb85760cba17cc48b00850b7e1fc83f700310b6616c84e1059b0b3432942d9859a194c16f8649077e0b6217bc1e103490bd612384c085e70134028824d049e186c2f282f183c60692177c64905bf0e6431d42d98412124c32d4209841203d216bc18f02150b361cf863a859707cc11b42ad801a056a155c2a105ae0b3a153c309061a0a8c197429f8916058214ec3fb010d0a56222832c847f10ec11f4293805a02a2146c2e5009500ee201803a85130ab4155848684eb067c16141e585260a3426041b7836e079212fc2890981097621e80ea84870fd405c423f87ea03aa11ec013015108ee0f9823083770804626856504ed06e60dd81b9098108be14284c082c7058c636421786be0292005cc3702b5001605280050015082e15082d28413075c07c41e5864a019a0efc43f0379076621e84c0835f0aec2208c3b017106ae0af8278833f0a9c1528486833b150c29f419b895a30d20ccc489184d036e02780da830f16642a641858b3e14da0b3c5970a1d058e2cd888e82bf15b42b5413f8ada156209dc56d0a8d04e62b6853c826715b429041318b26161a096c5a30b0504ae2c5857c801713c40054129891230e2093c4890949047e2448c2a8237122c205410b895210d2082c4a709b503ee256823c81f3129c26c40f5894e1372079c489093d03b6255839081d712a421c40df89560e4a06cc4ab0729035e255838e8173122c20440b78916104205ac48b081902ce245840e811712a421b4087895210ca041c48909410206256824280fb12b411f407b895a08ea004c2ef001101d615482ce80df00ac6144001800228fa032c0011469016e0008a2a80b3000451340578002286a023c4e10981010e22084c0807f034c097403b8802006201cc545004b164c29d401f89d2092c60a40098392001e01c8007000212ac256800901de00340228a351462014c635810501e231cc0b180010956129c5158a1b1946285450c803b023e007c01280590a02167428280d900de28e419d8c1f147900960008197033632e45134009800e00040128007000200fc01c80070012058c0008a2b1922286c50f811f04ea32ac50c80c10002058c50d803b00a612ac2538c6b01e204b4294858b0a1201bc19d83c9147900fe0048a348073071c0e2800702c611fc2398221095612b4077800d01aa00e4098403d800228ba01cc045000228d45138425039628fa012ca310013011401384b3095612b40764007800e073400481d5011500260048007038e2c0c0008a31039a2bbc59084b3096233440228acb037a009c0128c890056066453a8a5100862c72004c03f007a02d401f803d008e08bc00381cd0072046c63a84b3095e12c42568273052a33440258045037a003c0068027004a322403a805700ca082412e855f0aba15fc2c5851d0ae614c40048b0914ee29540cf80f90dc5002608d84ab094e016c0048c1f010e0e1c17d8a5280cb11b423d8473095e08a40b5849f05be106202dc22f023628741c4835114a5015e10c80b8807b00e401f8007039a07540008a2b0956129c51f803d0105011e00381cd007200045138af515d612cc2588cd1008a06f40138025191200ac5368a4d033e2bc4021c32d01f20c5c372403f800e00e401f81d500ad00fe25784b300720a6400381cd094e12a4256803f16122adc57a8275045e226444a81d508962ce201fc4af096600e414c800700b601d403e803f045e01940218007007212bc259829900b601d403e803f045e0194023805b045e01940e684b308da12ac23d84a70962307402482e5081201ec04081bd00ce0d2c1e140818282058203dc473095e11b424f822f00f623840d5842504ea2af2023c4b3039a12c40df822f08da)) (q (ReplayFast.packedGroup 6 0xd341a2c461068a0c9c15d8936869b163c2c6858518260cdc1a686e28e6b1ffc1d2880a8e570e7c1d087fa8e2f200c379c3a50ff902fe05f85f78de617da386c44b091e131a286c2650a191bce1cf83a112f917de4da83a513250a961c382a501b107f60cd869503fa07fc15f457f896e02da28cc5f70a3114f603381128a331bcc1d0839712e513c649183a1126d134e1fc83f70e551176124859f088202e408d82b9186e1caa217c0b9016e0fe40ad43c5891e13221bcc4410022017c160871686bb07840d14287878a15fa142c39f050908f60a987a8842f0e7c1cc8908817f1bdc2208249017e03942d1823d09ae03ec242848303fe036410b805f05821174089423d817e05361e385a2817f1bdc220851905720b0405f872b029a0924390872b00f6134c1ae40bf8a3202fc16082b9047a1caa142c39913c902fe39a851905820ae437b844104921cec05f8287085e1c3205fc4410a320ae416082490e761d0439a86f7017e0a1403d848303fa056c08d40bf8492043c05f82bb06f214f412482bb022a01a427886b08e1b1cac1aec01306ba1c323a1c72100f514f64af853d0d860dcc4d0474188821cd428c82c105720bcc39dc14d0e551cd627586f68d9b1b341cc86c28a33110428c84410e2e017c39583f90171146600b801107ee146207ac493078203d2399c24903351c6612487188e5b1c8407d472b84921c8400c80e103351c860fe81ff0031143607d84790a191c6609e810e8e2f0c34196471383c609da286c4e304ca01f40e88104842f039437b82fd09a2085c00c40a5814a143409740f589c6099407a470f85460c1a386c48b095a07f41fc84868e131374264470582a6080234ac59f01711646167841c8aff168c32486950afe1c14384839708961c342c888fb09ce1bdc1d089728b23217c0f185910b9d1c3661984970dd6269a384c39713591c1634a857f0e030e5c4d5456b888215aa37bc48b088211fa2bfc249095a26dc22586f3088226d4055857f03c61bdc43086ff8ae2096426e46f79866125c4d886eb87e61baa379c9a3073625d22a0c5410b491bae2b086e583aa1072226c49703ee092422646e38896109c23184c88db31b644fd46dd981e00942b482768db30e7c4dd46cf82a614ba360c3a513211a7e367869e8d2b1a5436086cf873e0e8c39d46c18d2a1a7e4d983a70e991a562d18686889b03ec03d80e1039a1132343c6870d1f0e7c1cb89a88d0f186c4d94579989a15e232dc65b0cbb0e6c1cb89928cb727941d089888cb3120c03d43c381360f0a32ac9ad073625fa329c489095a07dc24b84868c9b217c1cb88608c931e9c1cb87a88c8b19141cb839d0e6919164d183a30e6518ee0fb80808c5309640dd460b874e182a30fc399074a261a30dc399073e278a305c399073e1d0223fc4ad08fd17e61cc83a5131517de1cc83a5073e26122fac399073e279a2f2c46b08de106210ec1f705e6098424b8223039a08722ecc39f0dfd0c4605b811b05820c422e7c4dd0ae1168e12480e50a5a03b424281cf01f5167e241819a871b0e34243459d814219a22cdc4ad049203942cd452f83e20802296c2490a5d12e625c852c8b3703b4238c4710981166612281f704c203ea2cbc5970b321cac1d087348b330e8c1d489748b2f0e941cf83a70e59165639e83a912f9164e154830680570b9c01582ea835706ac2d4459190be09644d640e981d209022c5c5610599161e24a841e8b07092c05542cb81aa0b2a2c0c015002202a22bfc90511f615dc2bec39711f915de24484e5098115ce09181108ae3123c12c84c88adf026c06a81128adb311c11d414d829a050c08d456b857610222b0c3f3092a10622afc7df04b21f2a2aec2f704f9058600881608ab711ac26040ab891202aa2acc2cb188e32f22a7c25511ad15361608159016504ee09d82068a8f124c07a453d86de25321a0c5ff099100fe03c803e842709241a0414b8296084a048c091017514ee12c8c4a833313940cc4529809e12a42558053154630cc0288a99039a074423d84730a510cce21d83328a2b137c28a453789be3102299c06700220c1a298c0e501bd14be072852d81da1214618452b809e01441654529883e0b32217c47900f510b60e9841a88570ddc3144139885a10ac09c442d8bda0e942f7442b888a07842eb4139827210ac2fc41398bf612dc16684950a52175c09c8082885710ec2fa41398bf60134028842d0856162409c81a4885712dc029805108560cdc22482cd0bfa12541348104885b12dc029804d00a217ac11281a5085a14d4012812d0ad20cdc13b85fd04a2127a216c053009a014422485290bae069429a812d085617e4217842d03da2ff2294c4430be90036009800d02c1084e109816a8a4b05040b5452387ea10ec08d452189c203d2278c4f1170d147e2468a108a0325ac225896887ff0ffc00c42918a0205cc14843c587160f1228ec43d08020bfc043451b8dd6054c379437386e20dcc4da451982b602ca086c10d09810a460b78bee84bf0a4412f45178306304228ac49301e5002600480648a2703940fb80fa8a230fcc08d450f8602021a285c44500c20cba284c4f31985136612484d887c7125c11183e2837707c40dd4507989a1594282c1e704f9140e1b38bc28a032f940bc8bf889ff05b40b78b8289f7125407944f189e2) (ReplayFast.packedGroup 6 0xb4a419c31b035120c60be8b4c8af70ee406c870f016915d621d883089db0c0406c44b5814212d20adc16902b50ee624080d905620c1a06dc3b901b615d42bd445d895210f4055419d891e06721d6c48f075a312a10dc191031200120a5c14b05a6117400b821b02d50b5616a84ec90630fd4085480f901e1592416c3fb05ad2096072824901f5203e2a9880d83e608ca322c55304610b5e21f82d6852b018414a460b8c1619122a6c4450a99102e21e840a81f3137c07c47d188861f422aec4ab09522cc46388c33000d10b624a842c8a8f157466140f9892603e40eb854688ab126422a81049013028c661442589c209a408281cb084914f629e877a900307ac0e147fd84aa1c223fdc2550fa91f961268137022913c6278839f074a24a2185c30b000d1f461fc815702351f1e08a8111011a0eba3bfc77f12411ed600c80e10e59068e0c181a286a30eac1a882788f0f2eec02d477782a61dda399c2550eed0a1e39982868f0b1e141cf87868dc7038c3714671898219c4088474787ea046c3a387a1806e02e2156c143032907f6241814503f9004e00982ac85470a8c00c40cd86160fdc15180b2818f03345d58b53018e2e92066c0c316ba03345e040c38182030c5b347839512001a0dec3f5037913ce27982008a3f147c4eb474d8e9a1f2219fc48f067d1dfe471825311111dee12a82788eef1c4c17b8cbc8eeb0d6c071830701b10676297819d067d1dce0c183d88ebb11dc2c84741893a07e424346f38de61d023abc25510511d4e0a98cbc8beb241412a88be87070e0c2fa4095812a121a3a6ca130306238a3a3c3f501d619fc08d41f983f21d1a0dec1bd02151d1e0fd80188e83225c12d88408e77038c06c4733873e0e844bf434180c20caa11ac255068208d238cc25504611c3601a80a88de7096412a88348cab061c2d34651844a020a1ecccbd04aa15b20a6c14d0ae106f60de843f07ea03ac05c811b006e055c1ec82a30caa00641c3c0e3070d0f760f384ee87b30a8c3288304870f0f1c07641bd87ea10fc075824f091612a426081bd02ae0564328845101720a8c18286550032038c07683d907ba0b4c1c3804505d51b8e1ad80ec837b093c0e581bc8da3094c0dd465586b60062327c24f07ea10fc0c7810b0c9e1b4432a85188da3195421f824f095215dc0c2465587ea10fc0c7810b0ca3072c0df464f81ca075c03e45cf887e12a421a45798bf219522b9c93f0d620dc44a6402b85d600ac022450d81ca036226ec005099f13a409b824905e609840e28298899b0e641d28858889b0efc18a43ff891e09641ff440f938e0e644fa43ff8896078c38443fd89b613221f8c49506af13941bb80f284f713941bb83d4830b0614102c399034b0e6c4be418593560e944c4415f87fa0ffa05fc1850ac9001600280bf02ab27f41cf89bc82a30e64437412b83760804128854500fa009407ac1810345001607a80bf135e001407a80bf015d0016002824901ca143426640af8732277a002c0f5017e243c09589df000a21d407a80bf13f608144ff844b0f72078c4e6844d0766123412884dd099d001607a80bf121e1ee40f189fb081e03d405f890f0f7227ec0f1812b13be0e6440981f10ca2193c07889cd06ae1244371825104ee06ec2b2856302a205542a18c4d08d2083c10183f1015a02bc002412b81ea02fc48787b90492078c4fd80e5139a26bc095820503ee11344ff8c3104a2112c2468181099216942d4818502be069413d80550ae504ae07a80bf10ea04ac4e6440f93fe0dae12c844b0b9d04ae05f881303e20d5424880e5081e1c64368831501360dc405683ab040615e41b540dd81ba04ac1dc45f58bea26da371c4df0782151a360c3990f6904a6112812881eb02fc07a8540899b08f426646b9873e26e234ac39f1391168e06a810e8b430e7c406459f872e0e7c3d3458f8a7605362d0852e81eb03d40a6458d873e2012266c3c7062903d612480f5017e13342a0c39f072e2692266c24901ca133229ec2f70405134e1cf8808899b1ccc0ff813d0525117614482d28527043c149811083fb02e401b815a817f07f4266880308ba07f405f814d09be1bdc39544cd88ba05341cf80bf03fa137c37b86f2885b0fcc216445d83fa10be217839f072e2002217c8030732203a207c0e5068b092411e421d8062044a0fec24903fa03942cf8345033612140ff80d9060e0044151821d0a790e26072824906f307dc0cd41fd83fa14621a6c44b0ae107f61bc844103fa0d3415d842e87070e5c1cf89ac869b0e5c1cf8934854b073410a807a83fb02fc12481fd054a03d628680e501e90a960fe80bf02520814112423d890a066a10ec3af01690816136844c83fb02fc0fe84e70dee0a1c05f81fd09ce1bdc1c1821d0a32168c1d5823d074a08143d1423d90c208f40f885410e1908164ba885b0d7207c43868153014208142d24287936e0e944ca41fd869a0a1c124851903fa04f420741fd8b3e07f415243838d8226ca1a6c287068b1104124869505821172143c0bf01ca0a1c27386f70a310a1e0728519050e0e64072837909a6110405c82bb12a10a1e12480e50f5226cc47e89b7050e078c22583450b1a304c2b8864d03ee0d341c1434588820d121c1c58f0b1a161460984c7099a118c1c4434d83ee26cc1248441136e112c07289a30706)))) (q (q (q (ReplayFast.packedGroup 6 0x18408843ad815a0ecc1d648a391460e8444d49fb89d204dc1c849e5873224fa445c9e5127121564a083a70e511c0e44e83a70e0521262d282d8901f21141cc88488eaf0e6c491410f8eae20e43ab810f11151d5e40782530eae21524fac18309a50dd60f3837493cf054c3f8429783920a5a077c0ef022527260778870896708a4259426f84de272214ec301053916761cb89568383093c0e04329813e1672031c0630651027e051809f0d05249e1cc83a5124d27961d387228b370e9c2cd48a1914224e2284c125013a1422450c965114227944f349f3888a30ba4f7c3a70e4d27a613b818103b606fa4f3c39f12b527961df80f893c7152c1de49df83a2073c082445d849a11722c1c4450b05228638d8938853b10f414e41c1888a01840e0471b8732254a32cc3991141166e1d2871a8677091c19d4521831e196420b42398a4208e42764521887a0c040eb808a886314c42cd84310a590e3e1df8521077e0e3a3bfc1810efd024e04980ba896713a41268c8c895f05bc5e340fd895e03f425945138492144a1e4c3c917a127761278061088a070a4ecc24f088615da4ebc3770a290c5e2878481062d10760bc8b78843b0f245e74035806a087219dc18f067601f424181d705ad10662418479083a075420c421182ca08424e9c44f08590cce03a833291970aec3a7457f8afe03cc23a80b487f30fe40a0811a858b232c40942c3858a0b0c4e7c4410a2127361d2892e86e70144026805317310dbe1b9836e86cb0d9c1b28c0487930f241b4836518110f26605836718190f061e483c0937712ac4dd49c989c211524ddc48713730d6c1ac801887930f24270810492e70fd44b9452183ae14824dbc26500f7091403d473187520e9438e46b587521ad22cac595074e0e9439849b592fe28424d6c051009a2e5a4d4c36306ca2f324d1cc4f002a2a224cac3990e89264e24d83bf0a4121be180819e8e7f035439f45498a9209e242cc253189208ca411c2bb0485203e3ab88aa853b113c14e473f901e09e2064c0c9168d1be639f86f9013e0274405473f8d8619cc05186888467094c11947158e7e0e8c4db46f1873e1bc2388c711074e0e7c38a428d851a0cba2a8c14f0aa11b9e12d8c4a88ff1b9c23f40c58902031217dc44105f5207e25488588a3f130c28f42438876090a40bc04d10dd200625484a708e611ec22b841d095630cc0eb80068f6b09243da47f5849620023aec495083503161ac875c81870314061432788820d2c15d83268dd7094c4c5447f800a111423f42ed892a1baa105c2ed04160baa269c7f509a6205a3fac823103e0fc43fa498b83ea0ef24c4c48d04aa1a6426d84ca8b47026c2d14987888a0bd24c2c26f093d25fe2258a0e92eb110417e82b9065925ce07581d1010d24de24484e7086d15262a4820c8dcf10f423f446987461b9a1f7c1f508d10f4e1f7846307a6042a494c413090213b2443c255197d008e06780228d7f0aec443428985120b3a337c66f0d7e027c05186848d7f1afc04e880691e713a421b410f84a6096c479402d822200b40874429806600bc08940e9831e039c32780e8877710a41dd82308a1f10f4287401f88d611cc00f4195802e06540e8851c8807100c20946d385be02d22a3c92916f605f45f44375824a02742a3437386e6273c1b9837513410dbe36986c306de1b1a198c4e9049a0cc242dc1a1007208023bfc4490ae915ee291857a8e27060c444470f84b21c4a380c85b074a218220bc43f031e03aa209c30104b90c1618283a7074626d2142c2850e0226d21a0c44506810e461268298833f10f414e40d38282067a04ac413012a0e4204bc0970132034a209cb8d038e2e2c3bf870e81a7104c20b848681030734040407980f2034c3b7470f82ee2d0204ac09519a22e240bd81c7171902563bf8b8a8127024c04a439182fe2d020cfc19f07210c7618e870e8eff05c46688b888de70cf440646e18e260bdc382454f8a9e246233dc6f30efd19de06580d101a62e7a18ccad1159a0c6452346658cca19dc37380a10dc119de04e809f0ec1199633d8665014619da37ac037058d19be337873901421bd2259c4b3168a05d45a144b382ee05fc5ca44af895e12ca494c17102ee2dc2486c90d17b605dc5b0490d82fa05c45b144a5894a24340ba8b4c91c324dc4708929126e23845b5475784b21d5a49bc17b02fa05c45b9492982ea2da248fc1e3110524360bb817f176524262228c18883311e424184188a7b07cc29e48e182ee05fc0be8be0886b122c2218434912b091403e431188820c423a7c44101711c2e1f988948e0f1d3c385839f0e0d1d3e1d183a7116d1c4647e83a30e210c1639e839f0e9d09061d1839f0e6d011e253804681cf00540c781ff047e0904073830487fb09541fe877a91bb075c08548d9838e106a465c1530f7123260728598863f0c7c1a746f98e7a028437c48c7893a088211bc1f3030608da457c43f11330fec0854895839a107a0c6c18d04812246221811a885b10b429b488f860214c2052c4bf0221021604281170149222612d81f504610e36256838d1861221e22080b69107304412984f890fb21f40bd817117e921f65f6817517c521ce0a9881c90e30934088423383ea08ca437c051009e2e42436c44301712166127843f0aed20fe27283ec804f009c05448378552) (ReplayFast.packedGroup 6 0x1b4a106c48f0caa0832144c94b0fda079c336894f129a12544a383f3083605941e78289113e0d8c0d1814f11221e3a1e7c7ed04e6211c08e81f1091e09642778945079e1522144c94b0cda253c225894d128e1584164855d092a12240fb82888cdb2284216894c8347054c01cc1a300721d4a199c3330ac1143606985108a071fec3ef44b582b2055c00c44af844a125c115401b80361dba233c7cf073e1f321e9c3d302fe05dc5fb43d396fe05d45ba4115896a278a013c1150222023401343658f56054c40242ad800a0ab21b1c1e705ed0a46233866d07a505e62d48886810f0c042868481010d05b627482f88193301c1b28bcb06c62f22063c4af018e03240b6879f06ce2d62064cb6d06ce2d5a063c29102f205cc28140c3818e19dc06480c3019e2d52064c67701922d22257c97306ce2f142578b5a879326a41e446dd83ba1b724b9c79f17dd2456221821e92271f4400c8159016d2446255858292070e944e148fb939a24fa47ac489094e137c48448cd86021d1a447c3a71379191632284c890df12a421d89788a1f0fd4287485f842e078c2cf4671888219c20fcc2b9058207e2051c9c301461d623d4c9c7073e2812374c901073e2442234c4690f520e9c374481b889221ba40cc5450a7e009464981a910be2032202c093080a02ea14dc4b7097e0a6a205c39913e10af615e805f08151efe40c839f10151ec6482839f1229168e43784d288d30e7c234451d8f7e0e7c3d84217842e14722d0c5a1103515f6481839f1225156e22584d288e331342a985a284bb093c3e34087887a021c0e8825c81c3038461843c788e20f1a28ec57d11f511c621e84a904921474238850c8a3b039447a439388e6156a0c9c51d0726064c00c450d860214321e3c3c7111d058600b81608b47330c2d1880c8f6b23343da41b983721f1a47bc57111ee14ea466c1930e85148622788cc84730c0420b8521090208e24b3c45110592576270845313091ad622488ae8cdb060438c466b8cd61ad433648ff887625ca130c26111fe0bca044c3430111245e0f081a8921f093443a427f849e09fa066c0cd000d19960f086648ec704dc40389c8870f26e41c344e38ec6138a483c4e910e905be5da8b5102de2eb216fc9eb0736265a146c2df137501be03784bf18aa0a3247fc1ad13f51e7e1488b7702da2e023a4c1e711fd138e3d483a10f3d0e460e38390805f00bc3a4426989c609a422a48ff83c21e2247ac30109da037c24084d50a1d1c563ad83a314090bfe4e383a70eb500ee01d82ff00311bc63788714846708cc47e8c10919b126447a4893873e2332446c893073e223245bc3a5116d036e50e89e1073226c2044c08901b523f60c080d5125123de1d58449062d23d61fd8393039a106a45ac983074a2682456c6db08961b7a3ecc9c70fb222fa43cc9c508962702200c40105ff065417f476d8896272a39ec76d13560e7439e41d98952076243ac4ab098110464da841085ff0bfc12e481585fe08fa3c3c78713f519d61a783ec89ff096c33a40fd81fa129214cc1c703a60a6220ec41d09fe2dbc0b98bf0883b2fec20e8be68037007400d80948fb3060c3d7476d874e2652080c6c503ba054c080475191421fe2266c4cd0ea11da63b4839f0ed90ca619483a5073e26422a0c54111ea0e8447e4541873e0e9447b40af902a150405747a384a6332a3b1c39f074a1e8a3b0c761073e1d8a3ebc3a1115916362c6881284af1f5c1cf87d88163095c058820e90cf079c34c483d8302222241dc83d073e20ea285c9dd038a0702151c50b05460d02194c97b074226ca04fc09f06521bb2335c3a70cd5218e25581d88a43091c2904775802a1dd2430c8a112cd12861fb84a0823b139432840db823a036a3a3c43b0e8d06f621f81bc8d2b1a54503484b937e0e7c4ff468f90c60e7c43a461b8b3e1a3c30d818311851a3e34781830c9b22d41cb88b682a319341cf8150902b15044d7468f8d1e26ca403c1370fca0234438408f81ca1364149808f0335195632a82d88e9720541cf88068e9306d4033466b874a19aa1c7c499071d1ce639c839f074e1d2a39cc9b107461ce230fc61f12ee0e6c4d2472f921e0e7c47f472b8e5e1caa39bc84b12ba263218ec593063a0ba2395ca1b0e6d1c5e39587168e031d24380485790f20e7c433474987420e7c42b46fd922e0e7c48345d98bb221841d186fc8e5f0e9c1d2872e848309043a489ae8f231e2c1cd87908c8b19142d24a23891611040234a1f874e1bb242fc0d500aa21c2401c4410b351d4642f839b10ad1bc61d3839f0ea117661d385d88d8304dc002415f82be106a324c24f07a1029604680a48b3f167c360864889430ae43a74033805e00cc08a42a187e6128415085908ddf1bc437783a31005263e24d810503aa088205bc441016d25e62748c16862325e44c783a513610b9e15d834b064e090c61982e684ff12ac1e8422f84fe08ba0fec48303f902de05b82b9062107f60fe811a943b0e5c1cf89a692f30e7c1d0897894370ea44bb495d874a26ba004c0090f0d230e1cc839f11851bc61d386f08357048c0d584c885ef32f417b869892470944289484b87420e7c4bb474984820e9c3a4473190960e7c4224101820206a22cdc59b0e62248a060c95d074224b2042c0c1010928660a7814c8df71bec1d38844942b)) (q (ReplayFast.packedGroup 6 0x1c82153c39f037a0234127872f109622e41f38804851b21ac1cf887a80bb06f412784ab00ba137c0fdc3d10e6d017639b844300ba1024188405d80ba1c0439b87d1050e0a340de86e307560a9a02ec737037a017424181fb10da1f44146c2bf09e1017624484970fa2093c17780e305e6017414642f382ae056414642ef892e093c24482ef02ae10a44dd83f507710bbe17787d1137215ea177c24f00bb017448a42c1858222dc45842c1873e1f5a153c3dd0a810a8e0de85190b3e02340574295839607440df42419186193210fc7bb073e1eb202fc05f05820cb20fcc779073e1df20dec1bd04810796247825b099216942a9888911fa32c20dec1e50bb207e4378848f0c1612ac2cb848b0882087c182858309ce11a421b870704b606f426485a50aa62224658871303020354494869e837b087c2cb844109160c1427384370e0e182c25580ab037a160c23481f90de207942ec84490a1e1a7c3898555187a1b3a10fc21f0e21092e0f18628843f07942ec86ef03f21bc42cb8441043e05920fcc6ef0482182c2558597091611040fc84c1052a1c44125824508d21c1c08087390d3e113c28742958916182c2558597088207942ec81f9098207c40f382950e0e091c23486e10e72094422a42958b2e11040f285d90da2087e0a785110e7107e626f830483cb0c14120860b0b2e1ce4062c441092e122425584090ad60fcc16081f9090e26ec1fc80c4837b093437741ab8fc20e7c3f1409f813e1a9438e809d0fd5062e2a381cb11c103be1d3893a8173073c0e883c080930e9c49f400988f6153422184a101720aec02484ab09520c340048006811b03bc177824f142a023405b80ef05de093c50a808d094212d2077c1ab01de122c1278443008e062c0de40ef80c2093c221848b0356079400b8015002225d415183e5095a03ba0f2c1ab00c2093c221848b03ca0f94637878283cb0184221832b0356093c221848b054e21d41f086e3096a087a0d5c0f7027903be05480ee81ef018422187f500c21284489880702b21f4407b848b13e606ac1c3830c83570d0414a82bb06a503de2458061049e110c25483f511221f1c0f2818b037d028e19a834901ee0d7412880a311b60bcc48d88250a261214440844d04b2284207bc2f31236028c46d80f70f86078c13b8563182606ac50889031332270c1cc89f1010e283c28f82d883570f3427080a3061e236a07bc0a311b60924481899901ee138423e89c3089a102a07bc903133228441ae80a311b60924179891b010e03944bf8a150a3e06aa051c2f31236208407b80a31102094c20c833481470cd4051825101ee2084179891b08330f34209c4130136330c29f8c4d192615944f4823a8827018412782ef0226048c39f40a38146104c50840f794120f34179891b0f86078c0518a1101ee094412988810827270c1cf83991406264c4f840f790420bcc48d82770aca154c11d81810306283c4e183f50826102a051c82105e6246c07b81db08320f640c089031332028c0df841c883303dc179891b0146106420ec1e30f85106607b814f03b627741e640f785e6246c12a827705ee15942a9823b101a03540c0814f01460f340e087c30306283c494835c81470bcc48d825510421d640518cc30a7a14fc64980f710190f9e12a806107ce15946268553198615bc40643e78ef61a6409181db142a277406a855086bb0d744f843cf8d9e054c2a28025122d0f364e183a513310f26245886e8763054c38281e110310d261a48a0285e7270c17984e9073e280a179c9c3066a09341ae89f109560e94179899886bb0e644e14349873e270a19ac759074e270a18dc2550db90c3e37b8a0885e70be450441b98372057216bc55f0ff1031e063841c843b0f2410e42cf8ffe054c3d2420b86ee0d2c105419183220bca0eaca6500b721cc3e040018022012423d8473094e12a402d88010002106c280405b838e016c0ea845b00010b262b68cc2831f0fd42a68247031e0b5c40a81d70e850b0e1d880768107125404142ab87e612542c881d5059e1582144c5010a8d09d6204820d85560bb20b4c1dd0345056e0a7852280ef252403b89468243110c2458c2e80ef01dc106410183c2068a03bc101094e01dc24e83f3091612843a782c10b221d04499816913720a22080c7ed00ee12741f9848b129e04043c7844311221f4405c814f02b2048449281f9126626ec144412180ee0c3c4a683e311d204841b1889e8243127424584ad03ee09d2080c077032e083404bc49d07e612843a782c10b22056c1614077812e11243138625108e0b243c781e10fda054c36785450a7e009427a8c13035204044a7848f0992131c2308121066a0c6c1e6807706910406164878f129a040447487ed02a6211c3678545004a0d740c0849509ce03cc0f083f3012e113c4a581a3113e26dc20c82cf0556314405a41018f1e078424a8847012e09cc3f6811d02a61b3c31486d10a8a31344a7889f004a1594227800502021c7a189c4610626109a164c44307e6025c05c894d092a07541504097812e2532144c3991285025e04b8333128d083649283a5126505960f38628812f0a24474894b0fda25344a3848909ce0f9c111849507e610b42b080f3108e106c4a782c903e205940e6844b0aba0834128825b113e091444a8097059e0aac1e8801118a2) (ReplayFast.packedGroup 6 0xfc4342415786ee00ca0a8c3f100650506270826d03ee263c24f809103a205020a3c7a1023505160c1831a82870fdc059414184d618ea013c069004d039e1fa841702ae056407383030031044e122818904c601f207bc24f00c2044c0e040f58886102428882ed006e1f6a071c2550896123438440db8dd60ed428b40b783ba02be12c870881170f2c01940798e92057402d81ed04562fb2037c06f02fe05ec5b8406f970a05f45f9405f897e12dc14b829a8087072c46c403f91421aca00ec01d00f2327c01f403b87020c32019c1bd0066065c01d800500be095c019806f03e21c1407a808b088201bc0198043037a065c01d800500be22340a381950a7e304c1a681450a2a09d40cd408b806606f40cb803b000a050c02fc03b035e017c019806f04a61dda02fc1ab00de00ec01981e313ea220a01dc0f50076017c14e806f0066022c0a080f6811703d401d805f053a066a02fc06f008600cc10b805f0482094c0fd405f807603d40de82850912137c23f403b81ea00cc0cb81bd00760174057806f037a03d40198197007601741c1848f0086085c12c86f709d6217c411870901b61124199403b81ea10f40378033032e06f40b4830101c60544045884b00be00ec05b415182a205a603780430066085c1c18241015e094c24781dd11061dfc384408b860210f412d81e508920c5c04583ab0302312c2ff888882a301bc07a8043006622340a2870f09b623da0a0c1e304a613e4119406f80de119c03781bd01ea00cc0cb815100ba05040e4877702d2095442b828d053a064a0e4c06f008620ea0c9c06f10ca0e7c43b40f780861ba2037c06f01ee0e0c0e48221048202bc019842f02a606f407a82490086085c0ee819707ea208c25082430e8e148c190803700261f1c0c987b502461124128823109e508860218217006609540fdc777085d07260198197037a0014343824103f610ba0d7c1af03f606aa07bc0f7006606f407a819700ba051c0a180c5033503de11080f7050e00cc0ee80f5032e23340e4884b05ee1632143c0330d2a09540a4c77709a503de01981dd037a03d40cb805d0066060c21081490896095407b823188ca1c22110c033044206bc08081aa844300cc02180f5032e233439741af808615f20a4c04300661a5437e85a102d2051646a839f118104f60a9873280df04f405181bd01ea00cc0cb822100ba04f414380430912137c28a81ed06f6066c0fd81af080223341808863057a05740a2806f08060524470422181b604f614380f5037a04f4142848909be11fc290824103f61a1a09ec28701ea010c019829d027a03143d88231044104f609e8287893603d40218033032e06f43df848909be11fc0f68257085e06ac0f1828709a6277c0c1874b018a07240ae8bea850f10bc07a8033032e23342c6423182d21ea20cdc1bd01ea00cc0cb80db00ba066a09ec0f5008600cc0cb81bd0e5e02bc09e805d053a050c0b486d88357010c0d540f58bee00cc07a81530e2d03d601980430a82065c0de80f5000a0ca416081690e2d03d638b8033008615040ee8519037a03d438081f905820bdc3bb828704a214dc227831083f309240fb80e50a2630c412881810db903d601980430a82077428c81bd0d9e1b440dd854505820944012824901ca03d403e41c98066065c162839f06c904f635c89f88157060c07b404380861efc0218717037a093409e84ab015611042c68043827a12ac0de824d0066065c0e4848b03f2088427380ab008610ec00282c0844300cc0cb81bd0bee01740a341f9827a07240fc85f703f61ea410fc30111fd07ee080803283f306f409e84ab0916093401984e70156010c21d8101065107260e4815481ef112c11883bb027e118c07b41c9837a1cdc22e86d9027a00cc0cb805d0202050a0d7ca01073e27020cdc8bb073e233a0cac1bd0066065c00288bd073e23420a0c82b073e20ba09ec141050a00cc0cb819502ba14640de824d08ba02ac09e8005055a186c0148058832b10bc01981530a3206f41268197050a117405580050c362b040ca81cf0f05050628c8441015d04f627381ae81ef16a416c4033806606f40a0813d01ee066c0aa4143912622e209ec19b027900ee01d81430805066e0cd81410066139c24481bd049a167c25580431889066e0de81410066244407b80ae828300cc2718519095606f412685f709ce07ea019c03303360502089c11303020b2a0dfc0e50675066e0de85f7011a05520b2c2530825051e45f839f11a505164dc873b00310506019813d8f5e0e7c3de41058b4a048c2384033806606f415184e300ba07e43c281050ed2094c665821f0aca31343b0852f188a053c4e7410580661e14151876109c604140a78c450882144410f4105892e079c0de84e300ba07e465e83630a8a313428e84f50aca137c2828ccb04a20414224846107ae1ee4062821e81c7038c1ad84ec80bb0f1c0024033854606f402e808d049e142c0b0800d0282006409e8032828306f402e808d0a16059425584890286051c0a08145037e100c0e482950eba1a3c24b8405044105960de805d11ea142c0de819b054e0234127814f02c200340b282bf003210a401980d50246216439742bf837a066c153814f02ca02340a181bf03b61cbc368881282cb095c446816511a9066e046824f01ca142c0cd81610852))) (q (q (ReplayFast.packedGroup 6 0x93409b8027005501160068377074e065c27480450b56093409b802700560e942da82f90b7101161d3819701420e6400c83a5006216fc2e685c3095a09140b64031801a0ddc1268137004e00ac01886090083023c3234031826e093427482f9005100ae028852919720162014c603011e18ba00fc63f003e0e9c2e9401f8cae007c01984e904fe0234325839b0c69007e00f85e7005219842fd804d00a2054c0158535034d00ae027805300a2324c0968237066e18441328662805300a4019401f8bf600cc00f8611095a00ac21a86568057007c308803313f6076c02680510bce054c42d81ef038a01ea00fc52b0aae04c40288033003e198c02983370cc200a61e48656803f00cc07c801b8c960e6431f4019867a14aa00bc3a30742170a00ac5d3074e18fa009c6d50385004600c872103190036019801109ce04dc007800d0ce90046006859b001f0fc40068013002e063c00b8013002200541f884330946068c05e800d058e11b400780310fca05ac00d40178026003462a8c7b0fca1caa009c04109ce007c1f48c85086a275c00884a3023e02f41f8800d091210cc1ca801700260ebc292840701861f9449b822f04be039c1e980fd03c1005e00684e7003e0fa4642843500220fc4219839501e611d425180bd002e02940534017801a030c3f2866a802300540088045002e0adc174401789ce007c1f6811f0022011425183f1002e05ac00a83e90346321405e848902c2031c12f81b70b021f9400dc66f087205c4418401589ce007c1f683e9190a128c08f80bd07e20f2c244827300c6052c16e8015002202a4061802902c22384486828104be06dc3f2866f012a05bc0398119026a149c27e801b169a05c45a5402989ce007c1f682d500c60fa4642843518a215fa00fc3f1023e139c244828f0516007c079847307a20104014806302963144470402989ce047c00f8041001a04dc14580f308e60f441c9843b08ee275c14782830946068c05e83f100560f7c10e802905d20c7415b80d700dd01060208cd10afd01be21d8457001a10cc203806f10f213142fc406387e20b4a00fc1370e5600362738033001a007c079400d8066046c00683f1069600ac41b82d300220ad40314029814e2e9c33280c8801b071c08d80290066003425181a3017a029c0f2809f0871079628d83a706c9071e27384fb05a1046e27384a3006602f4006845d038e04dc02584fb0346139c08d82d1018e14540e58288805300cc006844109ce0e12006c15d023e07ec014844109ce13ec2518525091203cc239800d12f2097c04f84a4801b029c1d78013001a002448441a38346139c27d41a3834601dc27389d103ca03ca0f0c4ff0ccd071e09b827a834726041d2899e8237074c1c840a58b0210cc236870d014a046a0c7c1610dea10ca094c00d075d042e34d803f07e21a5a074c37709ca03cc2578c2481cf1a6c01f81510d2d025e111803c807f1ac404b84e7007e1abc3568495011610ec204820d01e502de07a8510812f1a740ac809703e202dc359825903ce1b8433c803f0d5e10fc12c848f015e09dc35684490aca0fec416810b0aa620f434940b7807e02dc3574097807e1abc04b80b79142274c356409781ce025c0ac80e90d26092405b40e7812e1a2c24b815901ce03a434981f701161ab401f86af08760fd424484a90a22051c3a3867f071a1a9c2bb83970d5103a60e386b281cf122401f86af0952228426f843b0981025e01f86af0952025c45084df07a2093c05bc669074e1a9204bc68b02b21a7404586b3007e1abc04b814f06c61a4c0c780e6812f00fc357843f0a221ab201fc6b101d219e401f80970d16068c34e80b702521aca0d1c08b012e1a2c01f80e90cf20784358848909ce05640a981a30d9e1a4c2a28437004a13d4220846110661a8a01fc44b046200fa04bc08b0d5a03a43528097074a1a8a118c6b10892112c11886b281d3022c35886ad01ea03a2118c42d0d5908861f980b4842f03e4019420b84b60f120fdc6bf19a207220f2c475119502de24780b683930fc410540e987e62242058c4910161000613884a90956000418540e783ee039c07440f58556128407a8c50838f19e409e869c838323c40f1879a81c7038c04541bd8aee00ca071c85301c606f40e08441091610dc41486fb011a11743b3810110a107060de82250106213a0dec4e50e61038e42183a51089022e07188ed011621341f189648317262c03b408b811624e43f881f10d56045403b408b9272022c07188ed10c2094412d84c5114a09141d38723037a256c09b89fb0316009c0e3815d0396151a0dec2c310c1022e445808b12b6038c47681370fe2218449c81bd04b622940c58795079e0e6402a895303730394438418b895a038c476896509ce122409b824d0372012c43085cf12c6112c14c818a837b24e4045895b01c623b409b824d0fe2218462585a5189a11c445283c309b21c6a071c7f112c206f442681f110c2096407181e70dc20dac3ca896712c506f644580e312720e641c4895281c72294445896501c6258c4308033103e1e544f383630fe1038e430807703ce038a05ac495054202d20d7c4530ae906ae12d80aa8337223c3aa40f9871e03e209dc13b06c10656496889b0f1604043f4419393de24fa07cc3bf01f2028a0b4c1eb13f5056634480330d06) (ReplayFast.packedGroup 6 0x24fc2678853026e09343fb83cf00aa0e6408880e512ad01ae03a870a80cb124c24c80a280c7038c3e54061989a15943d1405992020544473405387e607dc256848b093a014c20d81d70126231a029c3f30ca607dc256848b093a085404082a5013212fc286840880a3239c482803307e22402004c0090869013e3fc825b0fa9000e0018162809b000c06e4045820222ca020c1f103c604aa015c899014500a622184a90012033200cc02b0e89003e014800f003227ac221848b0e7a093c023808d0cb50066014800f0032255c02080a30ad60612020c00f00f10066014800f003200a2015c3a71355006613480a2801f00ac26f8493001e09cc00c86508063055c006400f805600cc1f88377001e242a015c03104e60104112802a808324d41cf895104de2552018c8eb04d22552015c4df01062552014c02912b227b401982e70af100a64fb815712b1008e1248576803f0aa4158841e803300cc24b8356802b283407c89fc800f00cc00386d7002a1a8400c824d09d2122c22088750d9900563668015042e1b7a00ec09b01ed005636b8019002a1a6c00e8007800e1aea00ec4c3011a021c34086db115a078c363836b091a1a4400dc9230e11006633983a70d85005e16c810507f9005612a815903e61b8434080070d76104c3398ccb0aca313440486c2800f0e943614003803200540018007074e177a00ac003009a01440f182f1004a15a413e8125002e00540ac401782a6056200ac1e3009a014417880250ad209f429c8c3d01fe081a001c0070006013402885bb0b8a16f400a8153034214e461e8207014216aa00ac003003e170400381dd0b75001e0038003002a0e741d38636802b17241cc85c4800f001c0018015042e175200ac217000e0e9c3204007800e007c00a80030035001e00a83a3002a001c001801d0472005a00ec003002a16fc01185c7027e05e200cc003003e006200ac003003e005400cc5c1074e185a00ac007087e0054001806f0032091c11c85770c620ea42e54019800600642df83a70c09006600380190066013c02882cd002a000c1f8801d0b8e123411a84490666173200ec2550a120e9c2db4019809e01441668007000617c42de848d075208d440d85ec800f0064003801c8047000c00f804f00a216fc1a385c0800f014c02883370b1204fc001804f000e0d1c01185be800f007c003402380a6014419b8589027e04cc027804d068e00cc2f4810b024a008a00ec0030ba20e9c31e40198006006400e8017005217441d486328053091c00a800300de014c02883370b1204cc01483a90b9613941e885cc8053091c00a800300de013c02685c30c6215dc2da81250272008e04e8102803b006400f8615003e000c1d485c080370e8c2e04019802a000c0378247088a06f200ac0150007000c00d801d0a6a04b4649801f00061874019804f00a6014407c8663068e184419b8661010e006431a401d800600742f3801f0672187200ec003003a18d40468656803b000c00cc3a50c7d000e0018032800f180429585ea80071224078806b000601b4027805300a20f2c2728019103e093c00389090aee00ac0d9804117aa04240838bb717be00c40148c0307da033c00e812f16fa149c170816700463002020c81f000e122427289090612207c24484e5000e24242c9824f0aee06cc4ec804f00a21dd4020838b01762ef45e98051009e011402c83f106ee115c5eb8bd906ce21e41d2862c80b3013c028806916be16cc065842b17ad0106272881f000e12244848059020e010202cc4e507d20fac1bb831e80571224272881f000e24244ec804d00a200ac40b83730b2626b402c838b173602445c783690c8501661848372808b03e4184402b809a014c015824f103e001c2bb81b1172606b40bd8b9c80830c24183835901d900c6272881f000e00c2015c81f09121394003890903a20734015403186ee018a015c593060e0ac42c382cc800f014c02684ab0a52001c0388a54800f12ac030802b039e0c24003402b8a52014c028802a8033014c02880190a5232e4015c9a315e9006600f80188053041c1a7883e8033006427284fb059900660148249003201042f74019803217ac2eb85e9009e013402882f10a6a324c1cc83470be603e42fe401980a60134028803101420e6400c86070bb6180407c802b0c260bc41d285350c0604b410f83370c1900c602680510b6216b42d7852b0aae0094178402989ca15dc09c802900820e9402285b505f200c2022c0a10032180c17c802a8083013c02885df0c0a054c2ac40318b7200ae05080190c1100a62bb84e5009a0144014812307b600ac1d2804105f2186401885e28083013402886150bba00c617880bf0d8900ae2bb84e5008a18ac1cd8637086214c429684470b2607442c5402980520114315839b0c6e0394149863908761dd2014c22d074a0e6401482f90081007e01984e9003e00341bb802b00b2093409b802700ca177c2eb85ad01420e6400c83a500610196029881f00c612ac294806500e301c462740638912242431183a50c410166019801f00b201bc01580730b060e940314073874e16ea037cc6b0a51018e1d385c280b300cc00f802b0bde16dc2ef85c5013a006430284ad0752160c315402b801a0ddc0158622808b0be431c402b832e00341bb8489074e011409c85bd12f2)) (q (ReplayFast.packedGroup 6 0x6144f5803f0576002201fc9eb007e0fcc051403f8e9e27aa015c4490055009e12c853f189a304c2b283510a75006600c8027006603a400440398026261a013c01900620022009c01319a2010c0098039091612f424484bb007e0b941718c5503860cbc02d8319004d00fe0278057013600fc24486f906de004c2448c550fca08aa02bc0130072122c25e848909762b4c02d8c550385013e0098c7b097600e425e804f0386122c24481d4809f3154009403f802600e457f8cd102f62b1a009c0130072016402b8ad88027122c2448a09007201640098b0b0012116458a841505d6013c244848b007208a4115837d042a27ec01f405982fe004c22f8a3680270164009803902fe05f45614059807228a4009817b144100de3b689c68027004c01b403f937a0e9c01f4057807205dc0ba8a28806f00dc245848900b2282201bc037001200e416d8a3b02fe2c3a01bc04f0916122402b8a33006e285c1af89bc80af122c094806301a2032c52e80570179018e244800680b311bc23586e50bc9015e01c8a6f043205cc5344037891604a2009c0370072122c25e84bb02ba058414f82c70646004a027ca2d007205fc57f4043891612244b24041932e0e944de403f891612243aa4039891611bc235848900862822013c48b0912265a004c0090066139401c848900b200fc03b804112f2093409b890f004e025c05e8057015a203a020c059001200fc0208063013e330c027807703e614fc2a1806d07c61bea036c48d04b6310a031c0330012016401c848911e61c0c019800900b2139401c848901e2008c487865900e5016601f807700e20164039837106aa01040508063007201b409d82b30812022a039c0330072002438e8023113901c60318071009e0104036836280e3018c004807111ce0e641d288eb11ca03140454071807e01040f9822d009e130c087883900ee0454473405980e200241d3805880e30104031803f013a04940368507040d01b601c814f0a22022a031c04f11de018c12a88a71276002401c803300460e9c392406391de24ec02080330072002401f80a101de1c9401188a70de60b2406a8181001200e40198023114e0e641d289551256104c4948797030625a202ec25903e2080c626856504f20e9c001404f809e25ac49d806d0065013e01c8009016e002424a804f114200cc004805d0239013e019804f00c624ec4b5806d81f20e644aa4063806600242728082809f00241118033007e0104272804f11de25ac25388a10282229c1ba87250c921e5c080895d12d1013e03b808b001200cc01f804109ca00e4288840909f6053c159836d04de2504050835502750106004803309ca00e43f980410ea209d427d404180ee1fac027835500821f2c24784c3006600e400482d70fbe287c01187d5007e1bac2a584f70aa60fbc2d48c11052215c421184d2809f01043e584c3001200cc2728039091224dc02787d5007e07d41d687ef121e287a020c7eb00821f7c0048033007212241d386ed0096025c4bc404183ce1fac50f800900661fac03b848d04e61fcc26184950072122401187d50a06262438483ab076611243f784ab0aee1b8c127875f008214441f98409028e07f4069815e80831fcc4f383a50082168c3f4400384b2152c2b285a5077a02c413b853b00fe0edc001405d8012139c01c848900ba003c487885480bb0e644a04023895a008a029c1e30ff900e60458441007201ca020c7d5028a1fe201cc08b0882017401c88e5074a014201cc4bf0962022c25b83d100820e943c684bf0962022c02083a5073600e422084b707a210ec0a98070808300e425f84b70962022c1e88009088210ec496878b03c60dac03181951256014c04140398072010425f84b10116110425b83d10876166c03680f9001e249c3ab406d8182001408088a2808300e40458441097e12dc25883d10f161e441d080f90f2500e625f84b1011612dc1e8879d02a601b425f84b1011612dc1e8879d03c61104498843b12de00e41d488ab0e5201041cd80e5001d01b625f84b1011612dc1e8879d088224c421d806302a601b41d4872903f20e6c007407180ba00243c6859b00b224d449e81dd0ee618a444e81f910890176038805d087e111449683a512790176038805d00ea022c21d88510f3207c436789690a7e150c01f800900ee03d405684910422088203ac07109a610ec045407180ea01c4450812100f609a43f9407b820209a43cb407180ea08b4210807b089601c4036407b807e01d4116842100ba12fc25b84b10116018c1e8806d0416096c2d38187031501d603a807b0882022a03dc92b074a24ea03ac421001212fc25b84b101160f4422083f300f601d409b80f5053202d203dc803011501d600288a280e71fa41d287ea80e3110c045406d92de1fe445581010f3901761f1800880930f2401940098fee23ec04580490e4e01b4454805d12e20024478808d038201c4043807712da12341b5844b0036214a02ec24911420234511895f00ba1672036c07312e224fc019839900d901ce0248727001223c412a84130eee1e6a038c9e512ad01b607c89568013064c01980090792022a004c7f700da22a4274896d02021e6c045827f0012255c1cd892e805f0024274827f0c9227ec017802880df123c12d8471109101b625684e900da1e6c324808a80db) (q (ReplayFast.packedGroup 6 0x13840328071035e004c3ec80db17fe21a40e58984805f1384253804b00da0c9c0178071035e00ea01fc005094e0db41b7857309c20f5402a834b002a110401f82fa800b00cc102806c80030014023805500020244036404780aa022c000400580ba22ca000c03d00020012022c3a5133900f600a843b0021009e0ad81ba803712344c1400d8f4a01143ff400b802200d4006824906f20044000800b003607b43a48035044e02245f6401b80020054008843b000a01a402c401180220e6400d401f8002007c3d28027002200d625b804e805f3144017402780020e643d7401f8002009c0f68035044e007c124800b10fa07340e9807c806b07dc00080270f12079c019807901161f24016801308760e6c008402d849201d4128839b00d603ea014c3a50f5d009e019800109d2013c3d2839b011d007e1cd806a8037028c0048011034a15ac00a401180d612b412480270022006c11e8249000200a404083e100fe103200dc249003608f4040401b802212b4124802700020d1401483e1022200b400d8c310e4201ec033401b849214cc03d81cf0e59004600080050492086c618807d09062372006c20500d5000600a8001011a0812000c01b001a0924256806b00020f4427583e1005a062401e8c3100fa0044242847903ae074c040801f01450036006806b0225003600680348037092400d8443008e00d6046865c8037193c0468249095a01ac1e8800109ae1354268807d01f6121404085930e16028a000c06b0492000400d802909020abc2218011096a00d4059400180d60002048c39912f9023e047859900d60152047c05900a9022e1cd806c80b3093409b84e904520cc4634805881130b3c1d2805f9016054c3d7405980be009a01cc03900b1021e22480390146020e03f819e8003037c000408181b2000203fc301000101ee17e800080d7039400040698322137201ec2490079018e00a8735011a015202ec39b042e000202cc82700261f7440580590fce0e9400a87ff0882015e02a80330732093402b405980a6095423280aa80af018c0004055802a165405180438ad60022020c1f303e220d201ec1ff01c100964ce83a51395007662685530039004e17f8025138e004c48e80410f8a0154442805711be0e7c0ee81f5007a284c009891d04b203c413b85650ace158c2a981871826010c0034057807a284c02a8885091e004c48e80410f8a009400089c701ca0e944cd804f002a078c05784ef014611241d5856b062a037c25c847700d5015602087c5004a0004009891d007a284c1c488df04aa004c0a4891c8083271c02084d3007a284c009891d11be095420983a5133501060198041110a004c012800109a6271c48e803d1426197c1e589db00ba0e9404d8213133501060128389000100961cc89c680270bfc00c801500660bfc09b804111be134c0f987c5002609441d8401380660bfc09b84e9049a010446f84d303e61f144fd81db02a61c142a2802503520154009899b074a271a020c041140a091425687c509a6015c0b6899b07521d6c36084dd110a0f3c1cd80550372000202bc2ff0082281427484ad00b2111c027c6f7002901061e580050e2900f601980f9081d00e62ad8826805f110415c8142805303b4000401b8dc60002005c2490852002a00cc033001b006c21a8443001a013c274827f0ec601a4017803d05021e1a006c4e9003609fc09084350886006400680390a2210440144039803610d409b825d18aa06d43c3401b80120054006c3770019005603f819b002a085c5064015802a006c48c401582aa01ec3e0824d04e60f2c01c84e9026e005443f881d008207c402b8a0b0356235c072887100aa0f3a03dc07b02a901fe0008399137901ee139803903d612ca01cc91900722464274824d00f6232402080571416235c3e08101103901ee48c87c109d2093440e82df00b6282c26e810111ad00e6126803911ae01ec50680470936109201cc4e904c200e203dc0191416093409b881d00de21fc133816880ef09340328425008d01d622582770e1215942b484630b0a13d4189401b80ea09cc03c81e7033606fc4ea8a0b091a0dac225801b10fd01d6139854f00ea09cc2a78cca80eb158c60980751416275424684cb09920eac2248317008101d62b18c1305b212344ea407386ee0022038c0f90171007665e8cc3029e0072011c0f9004501b607c80008027004c33840638026241a02dc01303b10166009897880af004c431404f802623ca023c013008d012e0098908807f004c086403980260bd2013c0130981008e1cc80008033004c2e74001801200fc0198377001a00041f8890a800300240198001007e0fc4408400f83ea06aa000c03f006600041f88008800300cc4d3800102a6008c0508207001200fc272804f001e0ddc013804b03921332000c0330072004c00784c304e600fc00c804f0066139402b8649011a110c07482f50001015e01983cb0046013c00785e10ed61e9c050805d0f65008e007802300ae19f402783ff0d19008e02c86cb00ae19f401f8019087a00cc011813d01cd015e00c80570d6e023436440598d6e015e1d286bc809700cc139803f044a066402540398f6e003c30f8019049e00fc27283e700722312027c033007e125c1ab8008809b0d0c0264043891e096c373806d19621324044820e807f) (ReplayFast.packedGroup 5 0x6600140018001001100160198005000e00ca001c003095d00061ab8000800f049c000400580e60002001c0090062000602a8005000e1d9401780030072202c000824d00660e94274805b0ffd000e002880b0022000c02a400780c6001602a800500320002002c00b000a004c000800702021ebc00a83a500ae11040064007800222fc01080570882235a002c00100920052000c055001e00140128001000e00a4000801f001e008400b8013003a028c12a806300361594433401b8aa608ec0c08451115d001e00e8001003e003c4be87ff11661e9412a824f000e048c23885651995005e00e8001003e003c00b80230ffe22cc3d2824f0036001e003853c8037095409184710b4a006c16c4023874a005e225801d0002007c007880b117e1ebc2fa824f116a123400b400180020076028800f00990006007800103c60074011813d0041008e124803d03ee004c01688b5089625f424683990e1201ac1924021917e0e94459401d801e1cd2008c3a50ffd003e00780a3008601e2007c08d0029000e01a80108003000c1168011006a000401e8013003e003c0228011006a00f4009801f003a0ffc1d2885c803b004401a804c801f272c02883ff10d1000e01d80f10082000c011800f13960144434848f00660f2c00e824f004e00fc0ed81e9004206040158013006e01bc09183fc80431c641ec85550aa600840c38565067e02143bd402b887e077c0158a18807f0dac44186ff0026060435a80a2803b1ebc02f824a801f00ec0208003004619ec00e803f001e1b843b8400f808219ec01f8047008a123c1d287a5001e247c02980150026060421d802a808f010433d803f008e1f2448f839903021d3400a807f047d011e1cc81e7008d00fe42089210f12123c0558013074a23e41cc803f01450076011867b000600ec020804b1082248400e804d874a23e200ec48f003a169416c80a300260e6401f404b804619ec001803b00960e94209885c8097009c003c0a1000d009e0308cc280470014001803b00460144434825302ca1ebc0f1891f0fb2009c00a4003807622fc0018023804600ca001c897106a183c02080f10cf6238c1cc839f074a22cc3708781008e076c0f489dd029e0804279858f033a0534626811700060132023c36b0dfe004c0518449010500ee01d87dd002200d439a403f887a01fc1fd819f01d611240c0864480771f9c40587d3073200cc1d2806d0ffe018c41380870eca123c029402f806600bc01189a0805f00cc02a807700da0e6400284e100aa129c025803f00f2138402880650412001427084a70096013c0038065005e0dfc3d781e3117e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19412 : (runProg 6 (evenMask 217) (s19412,get4 s19412 0) p19412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h84 h87 h90 h106 h107 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s19412 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5374 u90 90) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5843 u51 51),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2550 121),Z7661,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4371⟩,⟨⟨(R u7 Z344 7),(R (R Z5501 u51 51) u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1637,Z6180,Z1637,Z1637⟩,(R u121 Z2961 121),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u46 Z667 46),(R (R Z5612 u51 51) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1905,(R Z6496 u28 28),Z1905,Z1905⟩,Z3373,Z4962⟩,⟨⟨Z1023,(R (R Z5720 u51 51) u107 107),Z1023,Z1023⟩,⟨Z2295,Z6832,Z2295,Z2295⟩,Z3757,(R Z5233 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5410 u51 51) u60 60) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,Z2719,(R Z4471 u36 36)⟩,⟨⟨Z456,(R Z5524 u36 36),Z456,Z456⟩,⟨(R u65 Z1689 65),Z6268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z3119 u116 116),(R (R Z4836 u60 60) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5652 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,Z3458,(R Z4994 u36 36)⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z5759 u60 60) u106 106) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7039,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3880,Z5260⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5441 u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1498,Z6032,Z1498,Z1498⟩,(R u126 Z2815 126),(R Z4587 u106 106)⟩,⟨⟨Z547,(R Z5550 u106 106),Z547,Z547⟩,⟨Z1757,Z6356,Z1757,Z1757⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5671 u36 36) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3564,Z5029⟩,⟨⟨Z1127,(R (R Z5779 u51 51) u106 106),Z1127,Z1127⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z7198,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z4071,(R (R Z5301 u50 50) u60 60)⟩⟩,⟨⟨⟨Z293,(R Z5466 u106 106),Z293,Z293⟩,⟨Z1580,Z6108,Z1580,Z1580⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4715 u60 60)⟩,⟨⟨Z631,Z5583,Z631,Z631⟩,⟨Z1857,Z6424,Z1857,Z1857⟩,(R u126 Z3293 126),(R Z4921 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5693 u36 36) u50 50) u51 51),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2160 u58 58),Z6779,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3613,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R Z5818 u51 51),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2490,Z7490,Z2490,Z2490⟩,Z4221,(R (R Z5342 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5378 u90 90) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1341,Z1341⟩,⟨(R Z2607 u116 116),Z7778,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4399 u50 50)⟩,⟨⟨(R u1 Z398 1),(R Z5508 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1643,(R Z6196 u28 28),Z1643,Z1643⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4797 u60 60) u76 76) u90 90)⟩,⟨⟨Z683,Z5625,Z683,Z683⟩,⟨(R (R Z1921 u69 69) u103 103),Z6512,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3386,Z4971⟩,⟨⟨(R u87 Z1051 87),(R Z5730 u60 60),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,Z3809,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5419 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5986,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4491 u36 36) u50 50)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5530 u36 36) u60 60),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1698 65),Z6292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4842 u36 36) u76 76)⟩,⟨⟨Z775,(R Z5656 u36 36),Z775,Z775⟩,⟨(R Z1972 u110 110),Z6608,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3472,(R Z5001 u36 36)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5764 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7072 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3886,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5446 u36 36),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u126 Z1536 126),Z6048,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2825,(R Z4631 u51 51)⟩,⟨⟨Z553,Z5562,Z553,Z553⟩,⟨Z1765,(R Z6364 u28 28),Z1765,Z1765⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4877 u50 50) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2052 u36 36),Z6733,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3572,(R Z5036 u50 50)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5785 u106 106),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z7241,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z4091,(R Z5312 u60 60)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5471 u60 60) u106 106),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 Z1588 87),Z6118,(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4739 u36 36) u76 76)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5589 u36 36) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1868 u116 116),Z6448,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3306 126),Z4930⟩,⟨⟨Z958,(R (R Z5698 u36 36) u51 51),Z958,Z958⟩,⟨Z2207,Z6793,Z2207,Z2207⟩,Z3617,(R Z5212 u106 106)⟩,⟨⟨(R u56 Z1202 56),(R Z5824 u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2503 u110 110),Z7500,(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R Z4259 u90 90),(R (R Z5352 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5392 u51 51) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1365 u28 28),(R (R Z5868 u51 51) u60 60),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2612 u116 116),(R Z4415 u60 60)⟩,⟨⟨(R u65 Z424 65),Z5513,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1650,Z6232,Z1650,Z1650⟩,(R u57 Z3034 57),(R (R Z4811 u60 60) u76 76)⟩,⟨⟨(R Z702 u110 110),(R Z5633 u51 51),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1925,Z6520,Z1925,Z1925⟩,Z3417,(R Z4981 u106 106)⟩,⟨⟨(R u87 Z1064 87),Z5734,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2344 u110 110),Z6920,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3829,(R Z5250 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5426 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5996,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2755,Z4527⟩,⟨⟨Z512,Z5535,Z512,Z512⟩,⟨(R u65 Z1704 65),Z6308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3197 126),(R (R (R Z4847 u36 36) u60 60) u76 76)⟩,⟨⟨Z781,(R Z5662 u36 36),Z781,Z781⟩,⟨(R u7 Z1981 7),Z6652,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3522,(R Z5010 u60 60)⟩,⟨⟨Z1109,(R (R Z5769 u51 51) u106 106),Z1109,Z1109⟩,⟨Z2407,Z7091,Z2407,Z2407⟩,(R Z3999 u76 76),(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5450 u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,(R u87 Z2864 87),(R Z4651 u50 50)⟩,⟨⟨Z561,Z5568,Z561,Z561⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6382,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,Z3243,(R (R Z4883 u50 50) u76 76)⟩,⟨⟨Z869,(R Z5680 u36 36),Z869,Z869⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6739,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3589,Z5041⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5802 u50 50) u51 51) u107 107),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2459,Z7262,Z2459,Z2459⟩,Z4107,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5484,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1602 u79 79),Z6128,(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R u121 Z2952 121),(R Z4747 u76 76)⟩,⟨⟨Z652,(R (R Z5596 u36 36) u60 60),Z652,Z652⟩,⟨Z1879,Z6464,Z1879,Z1879⟩,Z3323,(R Z4945 u90 90)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R (R Z5707 u36 36) u60 60),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2246,Z6805,Z2246,Z2246⟩,Z3663,(R Z5220 u60 60)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5830 u51 51) u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2524 57),Z7518,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4279 u90 90) u107 107),(R (R (R Z5357 u36 36) u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5401 u60 60) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1375,Z5960,Z1375,Z1375⟩,(R Z2660 u116 116),(R Z4447 u50 50)⟩,⟨⟨(R u65 Z431 65),Z5520,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1656,Z6248,Z1656,Z1656⟩,(R u121 Z3055 121),(R Z4822 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5641 u50 50) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,(R Z6536 u28 28),Z1937,Z1937⟩,Z3443,Z4990⟩,⟨⟨Z1077,(R (R Z5745 u51 51) u60 60),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6976,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3861,(R Z5254 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5431 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1487,Z6012,Z1487,Z1487⟩,Z2770,(R (R Z4567 u50 50) u106 106)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5545 u50 50) u106 106),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1744,Z6332,Z1744,Z1744⟩,(R u126 Z3203 126),(R Z4852 u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z5666 u36 36) u50 50) u106 106),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1990 7),Z6672,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3530,(R (R Z5016 u51 51) u106 106)⟩,⟨⟨Z1119,(R (R (R Z5774 u50 50) u51 51) u106 106),Z1119,Z1119⟩,⟨Z2423,Z7155,Z2423,Z2423⟩,(R (R Z4027 u50 50) u76 76),(R Z5292 u50 50)⟩⟩,⟨⟨⟨Z268,Z5456,Z268,Z268⟩,⟨Z1560,Z6092,Z1560,Z1560⟩,(R u56 (R u52 Z2884 52) 56),(R Z4695 u51 51)⟩,⟨⟨Z620,(R Z5577 u51 51),Z620,Z620⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,Z3258,(R (R Z4894 u51 51) u76 76)⟩,⟨⟨Z909,(R Z5686 u36 36),Z909,Z909⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3596,(R (R Z5049 u51 51) u60 60)⟩,⟨⟨(R u87 Z1177 87),(R (R Z5810 u51 51) u107 107),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2486,Z7342,Z2486,Z2486⟩,Z4197,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5490,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6160,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R (R Z4772 u36 36) u76 76)⟩,⟨⟨Z657,(R Z5606 u60 60),Z657,Z657⟩,⟨Z1895,Z6480,Z1895,Z1895⟩,Z3341,(R (R Z4950 u60 60) u90 90)⟩,⟨⟨(R u20 Z982 20),(R (R Z5712 u51 51) u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6814,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3718,(R Z5225 u106 106)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5838 u50 50) u51 51),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2542 121),Z7581,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4299 u90 90),(R (R Z5362 u36 36) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5375 u90 90) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5845 u51 51) u60 60),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2551 121),Z7674,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4379⟩,⟨⟨Z387,(R Z5502 u51 51),Z387,Z387⟩,⟨Z1638,Z6184,Z1638,Z1638⟩,(R u121 Z2962 121),(R (R (R Z4787 u36 36) u76 76) u90 90)⟩,⟨⟨(R Z673 u30 30),(R Z5613 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1914,Z6500,Z1914,Z1914⟩,Z3382,(R Z4967 u36 36)⟩,⟨⟨Z1032,(R (R Z5723 u60 60) u107 107),Z1032,Z1032⟩,⟨(R u46 Z2297 46),Z6835,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3801,Z5234⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5413 u60 60) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1427,Z5976,Z1427,Z1427⟩,Z2732,(R (R Z4475 u36 36) u106 106)⟩,⟨⟨Z459,(R Z5525 u36 36),Z459,Z459⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3120,(R (R Z4838 u36 36) u76 76)⟩,⟨⟨Z758,(R (R Z5653 u36 36) u106 106),Z758,Z758⟩,⟨Z1963,Z6584,Z1963,Z1963⟩,Z3469,(R (R Z4996 u36 36) u50 50)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5761 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7043 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3881,Z5261⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5443 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1499,Z6040,Z1499,Z1499⟩,(R u126 Z2816 126),(R (R Z4599 u50 50) u107 107)⟩,⟨⟨Z548,Z5559,Z548,Z548⟩,⟨(R Z1760 u106 106),Z6358,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3211,(R (R (R Z4866 u60 60) u76 76) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R Z5672 u36 36) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z6718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3566,Z5032⟩,⟨⟨Z1128,(R (R (R Z5781 u51 51) u60 60) u106 106),Z1128,Z1128⟩,⟨(R (R Z2450 u79 79) u107 107),Z7202,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z4079,(R (R Z5305 u51 51) u60 60)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5467 u50 50) u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1581 87),Z6112,(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u57 Z2939 57),(R Z4731 u60 60)⟩,⟨⟨Z632,(R Z5586 u60 60),Z632,Z632⟩,⟨Z1859,Z6428,Z1859,Z1859⟩,(R u126 Z3294 126),Z4923⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5694 u36 36) u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2194,Z6780,Z2194,Z2194⟩,Z3614,(R Z5201 u90 90)⟩,⟨⟨(R u56 Z1197 56),Z5819,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2498,(R Z7491 u28 28),Z2498,Z2498⟩,(R Z4231 u50 50),(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5380 u60 60) u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,(R (R Z5858 u50 50) u60 60),Z1358,Z1358⟩,⟨(R Z2608 u116 116),Z7779,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4403 u51 51)⟩,⟨⟨(R u65 Z415 65),(R Z5509 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1644,Z6200,Z1644,Z1644⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4801 u36 36) u76 76)⟩,⟨⟨Z689,(R Z5627 u51 51),Z689,Z689⟩,⟨(R Z1922 u69 69),Z6514,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3388,Z4972⟩,⟨⟨(R u87 Z1053 87),Z5731,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,Z3823,(R Z5247 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5421 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5988,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2743 u54 54) u61 61),(R Z4515 u106 106)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5531 u36 36),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1700 65),Z6296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4843 u36 36) u50 50) u76 76)⟩,⟨⟨Z777,(R (R Z5658 u36 36) u51 51),Z777,Z777⟩,⟨(R Z1974 u110 110),Z6632,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3501,(R Z5002 u106 106)⟩,⟨⟨Z1103,(R (R Z5766 u60 60) u106 106),Z1103,Z1103⟩,⟨Z2401,Z7078,Z2401,Z2401⟩,(R Z3975 u76 76),(R (R Z5271 u50 50) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5447 u36 36),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1541 126),Z6052,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 Z2827 56),(R Z4643 u60 60)⟩,⟨⟨Z555,Z5565,Z555,Z555⟩,⟨(R Z1787 u36 36),Z6368,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3234 u61 61) u64 64),(R Z4879 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5676 u36 36) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2067,Z6734,Z2067,Z2067⟩,Z3574,(R Z5037 u51 51)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5788 u60 60) u106 106),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2454,Z7245,Z2454,Z2454⟩,Z4095,(R (R Z5315 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5472 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 Z1590 87),Z6120,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u121 Z2949 121),(R Z4740 u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5590 u36 36),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1869 u116 116),Z6452,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z3315 u120 120),(R Z4931 u50 50)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5701 u36 36) u51 51),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,Z3619,Z5214⟩,⟨⟨(R u87 Z1210 87),(R (R Z5826 u50 50) u60 60),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2504 u110 110),Z7501,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R Z4263 u90 90),(R (R (R Z5353 u36 36) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5397 u50 50) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1369,(R Z5871 u60 60),Z1369,Z1369⟩,Z2655,Z4419⟩,⟨⟨(R u65 Z427 65),Z5514,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1652,Z6236,Z1652,Z1652⟩,(R u121 Z3045 121),(R (R Z4814 u36 36) u76 76)⟩,⟨⟨(R Z703 u110 110),Z5634,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u46 Z1926 46),Z6524,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3422,Z4983⟩,⟨⟨Z1067,(R Z5736 u60 60),Z1067,Z1067⟩,⟨(R Z2345 u110 110),Z6953,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3830,(R Z5251 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5998,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2766,Z4539⟩,⟨⟨Z514,(R Z5540 u60 60),Z514,Z514⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,(R u126 Z3199 126),(R (R Z4848 u36 36) u76 76)⟩,⟨⟨Z782,(R (R (R Z5663 u36 36) u106 106) u107 107),Z782,Z782⟩,⟨(R u7 Z1984 7),Z6656,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3524,(R Z5013 u106 106)⟩,⟨⟨Z1112,(R Z5770 u106 106),Z1112,Z1112⟩,⟨Z2413,Z7096,Z2413,Z2413⟩,(R (R Z4003 u36 36) u76 76),(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5452 u36 36) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1554,Z6076,Z1554,Z1554⟩,(R u87 Z2866 87),(R Z4655 u51 51)⟩,⟨⟨Z564,(R Z5570 u60 60),Z564,Z564⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6386,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,Z3244,(R (R Z4887 u60 60) u76 76)⟩,⟨⟨(R u20 Z875 20),(R (R Z5681 u36 36) u50 50),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6744,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3591,(R Z5043 u50 50)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5803 u50 50) u107 107),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2461,Z7336,Z2461,Z2461⟩,(R Z4115 u60 60),(R (R Z5325 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5487,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1606,(R Z6132 u28 28),Z1606,Z1606⟩,(R u121 Z2954 121),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z653,(R Z5597 u36 36),Z653,Z653⟩,⟨Z1885,Z6468,Z1885,Z1885⟩,Z3333,(R (R Z4946 u50 50) u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z5709 u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2249,Z6807,Z2249,Z2249⟩,Z3668,Z5222⟩,⟨⟨(R u57 Z1242 57),(R Z5831 u51 51),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),Z7521,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4283 u90 90),(R (R (R Z5358 u36 36) u51 51) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5402 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,Z5964,Z1376,Z1376⟩,(R Z2661 u116 116),(R Z4451 u51 51)⟩,⟨⟨Z440,(R Z5521 u36 36),Z440,Z440⟩,⟨Z1658,Z6252,Z1658,Z1658⟩,(R u121 Z3057 121),(R (R Z4824 u60 60) u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z5645 u51 51) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u46 Z1939 46),(R Z6568 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3446,(R Z4991 u36 36)⟩,⟨⟨Z1079,(R Z5748 u60 60),Z1079,Z1079⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6979,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3866,(R (R Z5256 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5433 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1495,Z6014,Z1495,Z1495⟩,(R u126 Z2803 126),(R (R Z4571 u51 51) u106 106)⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5546 u51 51) u106 106),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1750,Z6340,Z1750,Z1750⟩,(R u126 Z3204 126),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z5667 u36 36) u51 51) u106 106),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1992 7),Z6680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3531,(R Z5017 u106 106)⟩,⟨⟨Z1121,(R (R Z5775 u50 50) u106 106),Z1121,Z1121⟩,⟨Z2425,Z7167,Z2425,Z2425⟩,Z4055,(R Z5293 u51 51)⟩⟩,⟨⟨⟨Z270,Z5457,Z270,Z270⟩,⟨Z1566,Z6100,Z1566,Z1566⟩,(R u56 (R u52 Z2885 52) 56),(R (R Z4703 u51 51) u60 60)⟩,⟨⟨Z621,(R (R Z5579 u51 51) u60 60),Z621,Z621⟩,⟨Z1849,Z6408,Z1849,Z1849⟩,Z3259,(R (R Z4899 u60 60) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5687 u36 36) u50 50),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3608,(R Z5052 u60 60)⟩,⟨⟨Z1182,(R (R Z5812 u60 60) u107 107),Z1182,Z1182⟩,⟨Z2487,Z7398,Z2487,Z2487⟩,Z4199,(R Z5336 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5493,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6168,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u121 Z2958 121),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u46 Z661 46),(R Z5609 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1897,Z6484,Z1897,Z1897⟩,Z3351,(R Z4954 u36 36)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5713 u106 106),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6817,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3752,Z5227⟩,⟨⟨(R u121 Z1277 121),(R Z5839 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2544 121),Z7584,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4307 u60 60) u90 90),(R (R Z5363 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5848 u60 60),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2556,Z7715,Z2556,Z2556⟩,(R Z4383 u106 106)⟩,⟨⟨(R u1 Z389 1),(R Z5504 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1639,Z6188,Z1639,Z1639⟩,(R u121 Z2963 121),(R (R (R Z4794 u51 51) u76 76) u90 90)⟩,⟨⟨Z679,(R (R Z5615 u60 60) u106 106),Z679,Z679⟩,⟨(R (R Z1919 u69 69) u103 103),Z6504,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3384,Z4968⟩,⟨⟨(R Z1044 u23 23),Z5725,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u46 Z2299 46),Z6838,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3803,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5414 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5980,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2735,(R (R Z4477 u36 36) u107 107)⟩,⟨⟨Z462,(R (R Z5526 u36 36) u50 50),Z462,Z462⟩,⟨(R u65 Z1694 65),Z6276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z3123 u116 116),(R (R (R Z4839 u36 36) u76 76) u106 106)⟩,⟨⟨Z770,(R (R Z5654 u36 36) u107 107),Z770,Z770⟩,⟨Z1966,Z6592,Z1966,Z1966⟩,Z3470,(R (R Z4997 u36 36) u51 51)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5762 u50 50) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7049,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3882,(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5444 u36 36) u106 106),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1530 126),Z6044,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2818 126),(R (R Z4603 u51 51) u107 107)⟩,⟨⟨Z550,(R Z5560 u50 50),Z550,Z550⟩,⟨(R Z1762 u106 106),Z6360,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3231,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5673 u36 36) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6720,Z2030,Z2030⟩,Z3568,(R Z5034 u60 60)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5782 u51 51) u106 106),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7204,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R Z4083 u106 106),(R Z5308 u60 60)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5468 u51 51) u106 106),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1583,Z6114,Z1583,Z1583⟩,(R u57 Z2941 57),(R Z4734 u76 76)⟩,⟨⟨Z635,(R Z5587 u36 36),Z635,Z635⟩,⟨Z1862,Z6432,Z1862,Z1862⟩,(R u126 Z3302 126),Z4926⟩,⟨⟨Z917,(R (R (R Z5696 u36 36) u50 50) u60 60),Z917,Z917⟩,⟨Z2196,Z6782,Z2196,Z2196⟩,Z3615,(R (R Z5206 u60 60) u90 90)⟩,⟨⟨(R u20 Z1199 20),(R Z5821 u60 60),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2500,Z7494,Z2500,Z2500⟩,(R Z4235 u51 51),(R Z5348 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5381 u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1363 u28 28),(R (R Z5862 u50 50) u60 60),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2610 u116 116),Z7791,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4407⟩,⟨⟨(R u65 Z418 65),(R Z5511 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1646,Z6212,Z1646,Z1646⟩,(R u57 Z3030 57),(R Z4805 u76 76)⟩,⟨⟨Z692,Z5631,Z692,Z692⟩,⟨(R (R Z1923 u69 69) u103 103),Z6516,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3413,Z4975⟩,⟨⟨Z1054,(R Z5732 u50 50),Z1054,Z1054⟩,⟨Z2339,Z6890,Z2339,Z2339⟩,Z3826,(R (R Z5248 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5423,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z5990 u28 28),Z1447,Z1447⟩,Z2748,(R Z4519 u107 107)⟩,⟨⟨Z503,(R Z5532 u106 106),Z503,Z503⟩,⟨(R u65 Z1701 65),Z6300,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4844 u36 36) u51 51) u76 76)⟩,⟨⟨Z779,(R Z5659 u36 36),Z779,Z779⟩,⟨(R Z1975 u110 110),Z6636,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3503,Z5005⟩,⟨⟨Z1106,(R Z5767 u106 106),Z1106,Z1106⟩,⟨Z2402,Z7086,Z2402,Z2402⟩,(R Z3983 u76 76),(R (R Z5272 u51 51) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5448 u36 36) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1542 126),Z6056,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2839,Z4645⟩,⟨⟨Z557,(R Z5566 u50 50),Z557,Z557⟩,⟨(R (R Z1788 u36 36) u51 51),Z6370,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6735,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3575,Z5038⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5796 u50 50) u107 107),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u46 Z2456 46),Z7258,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R Z4099 u50 50),(R (R Z5317 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5477 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1592,Z6124,Z1592,Z1592⟩,(R u121 Z2950 121),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R Z650 u69 69),(R (R Z5592 u36 36) u50 50),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1870 u116 116),(R Z6456 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3318,(R (R Z4940 u36 36) u90 90)⟩,⟨⟨(R u20 Z971 20),(R (R Z5703 u36 36) u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,Z3620,Z5215⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5827 u50 50),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2506 u110 110),(R Z7512 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,(R Z4271 u90 90),(R (R (R Z5354 u36 36) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5398 u51 51) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1372,Z5956,Z1372,Z1372⟩,Z2658,Z4427⟩,⟨⟨(R u65 Z428 65),Z5517,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1654,Z6240,Z1654,Z1654⟩,(R u121 Z3046 121),(R Z4818 u76 76)⟩,⟨⟨(R Z704 u110 110),(R Z5636 u60 60),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1928,Z6530,Z1928,Z1928⟩,Z3425,Z4984⟩,⟨⟨(R Z1074 u69 69),Z5737,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2346 u110 110),Z6960,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3835,(R (R Z5252 u36 36) u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5429 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6008,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2767,(R Z4547 u60 60)⟩,⟨⟨Z515,(R Z5543 u106 106),Z515,Z515⟩,⟨Z1739,Z6324,Z1739,Z1739⟩,(R u126 Z3200 126),(R (R Z4849 u76 76) u106 106)⟩,⟨⟨Z783,(R (R Z5664 u36 36) u106 106),Z783,Z783⟩,⟨(R u7 Z1986 7),Z6660,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3527,(R Z5014 u106 106)⟩,⟨⟨Z1114,(R (R Z5772 u60 60) u106 106),Z1114,Z1114⟩,⟨Z2415,Z7098,Z2415,Z2415⟩,(R Z4007 u76 76),Z5285⟩⟩,⟨⟨⟨Z247,(R Z5453 u36 36),Z247,Z247⟩,⟨Z1557,Z6080,Z1557,Z1557⟩,(R u87 Z2869 87),(R (R Z4675 u50 50) u51 51)⟩,⟨⟨Z599,Z5571,Z599,Z599⟩,⟨Z1845,Z6400,Z1845,Z1845⟩,Z3245,(R (R Z4890 u50 50) u76 76)⟩,⟨⟨Z881,(R (R Z5682 u36 36) u51 51),Z881,Z881⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3593,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2463,Z7337,Z2463,Z2463⟩,Z4119,(R (R Z5328 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5488 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1614,Z6136,Z1614,Z1614⟩,(R u121 Z2955 121),(R Z4750 u76 76)⟩,⟨⟨Z654,(R Z5598 u106 106),Z654,Z654⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,Z3335,(R (R Z4947 u51 51) u90 90)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5710 u106 106),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2255,Z6809,Z2255,Z2255⟩,Z3689,(R Z5223 u36 36)⟩,⟨⟨(R u57 Z1248 57),(R Z5833 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2538 121),(R Z7578 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4291 u50 50) u90 90),(R (R Z5359 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,(R Z2663 u116 116),(R Z4463 u60 60)⟩,⟨⟨Z452,(R (R Z5522 u36 36) u106 106),Z452,Z452⟩,⟨Z1659,(R Z6256 u28 28),Z1659,Z1659⟩,(R u121 Z3059 121),(R (R Z4826 u36 36) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5648 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1951,Z6572,Z1951,Z1951⟩,Z3447,(R (R Z4992 u36 36) u106 106)⟩,⟨⟨Z1082,(R Z5752 u60 60),Z1082,Z1082⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6986,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3868,(R Z5257 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5436,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1496,Z6020,Z1496,Z1496⟩,(R u126 Z2806 126),(R Z4575 u106 106)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5547 u106 106),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1751,Z6348,Z1751,Z1751⟩,(R u126 Z3206 126),(R (R Z4860 u76 76) u106 106)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5668 u36 36) u106 106),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1993 7),Z6688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3534,(R (R Z5019 u60 60) u106 106)⟩,⟨⟨Z1124,(R (R (R Z5777 u50 50) u60 60) u106 106),Z1124,Z1124⟩,⟨Z2427,Z7176,Z2427,Z2427⟩,(R Z4059 u90 90),(R Z5296 u60 60)⟩⟩,⟨⟨⟨Z290,(R Z5462 u60 60),Z290,Z290⟩,⟨(R Z1574 u23 23),Z6102,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u56 Z2888 56),(R Z4707 u51 51)⟩,⟨⟨Z623,(R Z5580 u51 51),Z623,Z623⟩,⟨Z1851,(R Z6412 u28 28),Z1851,Z1851⟩,Z3260,(R Z4900 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5689 u36 36),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6760,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3610,Z5053⟩,⟨⟨(R u20 Z1193 20),(R Z5813 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2488,Z7412,Z2488,Z2488⟩,Z4211,(R (R Z5338 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5495 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6172,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2959 121),(R Z4776 u76 76)⟩,⟨⟨Z663,(R Z5610 u106 106),Z663,Z663⟩,⟨Z1902,Z6492,Z1902,Z1902⟩,Z3353,(R Z4956 u106 106)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R Z5715 u60 60) u106 106),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6823,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3754,Z5228⟩,⟨⟨(R u121 Z1279 121),(R (R Z5841 u50 50) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2547 121),Z7637,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4311 u90 90),(R Z5366 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5377 u51 51) u90 90) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5849,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2605,Z7727,Z2605,Z2605⟩,Z4391⟩,⟨⟨(R u1 Z392 1),Z5505,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1642,Z6192,Z1642,Z1642⟩,(R u121 Z2964 121),(R (R Z4795 u76 76) u90 90)⟩,⟨⟨Z680,(R Z5616 u106 106),Z680,Z680⟩,⟨(R (R Z1920 u69 69) u103 103),Z6508,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3385,(R Z4969 u106 106)⟩,⟨⟨(R Z1049 u23 23),(R Z5726 u50 50),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u46 Z2304 46),(R Z6844 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3806,Z5240⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5417 u60 60) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5984,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4479 u36 36) u107 107)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5527 u36 36) u51 51),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1695 65),Z6284,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4841 u36 36) u76 76)⟩,⟨⟨Z771,(R Z5655 u36 36),Z771,Z771⟩,⟨(R Z1971 u110 110),Z6600,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3471,(R (R Z5000 u36 36) u60 60)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5763 u51 51) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7050,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3883,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5445 u36 36) u107 107),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u126 Z1535 126),Z6046,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2821 u120 120),(R Z4627 u50 50)⟩,⟨⟨Z551,(R Z5561 u51 51),Z551,Z551⟩,⟨(R Z1763 u106 106),(R Z6362 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4874 u60 60) u76 76) u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u56 Z2044 56),Z6731,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3570,Z5035⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5784 u60 60) u106 106),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z7216,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,(R Z4087 u107 107),Z5309⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5469 u106 106),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 Z1584 87),Z6116,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u57 Z2946 57),(R Z4736 u76 76)⟩,⟨⟨Z644,(R (R Z5588 u36 36) u106 106),Z644,Z644⟩,⟨(R Z1865 u116 116),Z6440,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u126 Z3303 126),(R Z4927 u106 106)⟩,⟨⟨(R (R Z943 u23 23) u51 51),(R (R Z5697 u36 36) u50 50),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z2198,Z6789,Z2198,Z2198⟩,Z3616,(R Z5210 u36 36)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),Z5822,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2501 u110 110),Z7497,(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R Z4247 u60 60),(R (R Z5350 u60 60) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5390 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1364 u28 28),(R (R Z5864 u51 51) u60 60),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2611,(R Z4413 u60 60)⟩,⟨⟨(R u65 Z421 65),(R Z5512 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1649,Z6224,Z1649,Z1649⟩,(R u57 Z3031 57),(R Z4809 u76 76)⟩,⟨⟨(R Z701 u110 110),(R Z5632 u50 50),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1924,Z6518,Z1924,Z1924⟩,Z3415,(R Z4979 u36 36)⟩,⟨⟨Z1058,(R Z5733 u51 51),Z1058,Z1058⟩,⟨(R Z2342 u110 110),Z6905,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3827,(R (R Z5249 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5424,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1461,(R Z5992 u28 28),Z1461,Z1461⟩,Z2749,Z4523⟩,⟨⟨Z509,Z5534,Z509,Z509⟩,⟨(R u65 Z1703 65),Z6304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z3195 126),(R (R Z4845 u36 36) u76 76)⟩,⟨⟨Z780,(R (R Z5661 u36 36) u60 60),Z780,Z780⟩,⟨(R Z1976 u110 110),Z6644,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3519,(R Z5006 u50 50)⟩,⟨⟨Z1108,(R (R Z5768 u50 50) u106 106),Z1108,Z1108⟩,⟨Z2404,Z7088,Z2404,Z2404⟩,(R Z3995 u76 76),(R (R Z5275 u60 60) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5449 u36 36) u51 51),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1546 126),Z6060,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2862,(R Z4649 u50 50)⟩,⟨⟨Z559,(R Z5567 u51 51),Z559,Z559⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6380,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R Z3237 u61 61),(R Z4882 u76 76)⟩,⟨⟨Z864,(R (R Z5679 u36 36) u107 107),Z864,Z864⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6737,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3579,(R Z5040 u60 60)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5800 u60 60) u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u46 Z2458 46),Z7261,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R Z4103 u51 51),(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5481,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 Z1597 87),Z6126,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u121 Z2951 121),(R (R Z4746 u51 51) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5593 u36 36) u51 51),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,Z3322,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u20 Z973 20),(R Z5704 u36 36),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2243,Z6802,Z2243,Z2243⟩,Z3645,Z5218⟩,⟨⟨Z1235,(R Z5828 u51 51),Z1235,Z1235⟩,⟨Z2507,Z7515,Z2507,Z2507⟩,(R (R Z4275 u90 90) u106 106),(R (R Z5355 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5399 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1373,Z5958,Z1373,Z1373⟩,Z2659,(R Z4431 u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z5519 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1655,Z6244,Z1655,Z1655⟩,(R u121 Z3048 121),(R (R Z4821 u51 51) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5637,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z6532,Z1931,Z1931⟩,Z3427,Z4987⟩,⟨⟨Z1076,(R (R Z5741 u50 50) u60 60),Z1076,Z1076⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6975,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3854,(R (R Z5253 u36 36) u51 51)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6010,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2769,(R Z4559 u106 106)⟩,⟨⟨Z519,(R Z5544 u106 106),Z519,Z519⟩,⟨Z1741,Z6328,Z1741,Z1741⟩,(R u126 Z3201 126),(R Z4851 u76 76)⟩,⟨⟨Z800,(R (R Z5665 u36 36) u106 106),Z800,Z800⟩,⟨(R u7 Z1987 7),Z6664,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3528,(R (R Z5015 u50 50) u106 106)⟩,⟨⟨Z1118,(R Z5773 u106 106),Z1118,Z1118⟩,⟨Z2418,Z7112,Z2418,Z2418⟩,(R (R Z4011 u76 76) u106 106),(R Z5286 u50 50)⟩⟩,⟨⟨⟨Z267,(R Z5454 u106 106),Z267,Z267⟩,⟨Z1559,Z6084,Z1559,Z1559⟩,(R (R Z2872 u103 103) u120 120),(R (R Z4687 u50 50) u60 60)⟩,⟨⟨Z609,(R (R Z5575 u50 50) u60 60),Z609,Z609⟩,⟨Z1846,Z6404,Z1846,Z1846⟩,Z3247,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨⟨Z897,(R (R Z5685 u36 36) u60 60),Z897,Z897⟩,⟨(R u57 Z2095 57),Z6750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3594,(R Z5047 u51 51)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5809 u51 51) u60 60) u107 107),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u46 Z2469 46),Z7339,(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R Z4191 u90 90),(R (R Z5330 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5489 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6148,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u46 Z656 46),Z5601,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1893,Z6476,Z1893,Z1893⟩,Z3339,(R Z4948 u90 90)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R (R Z5711 u50 50) u106 106),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2285,Z6811,Z2285,Z2285⟩,Z3715,Z5224⟩,⟨⟨(R u121 Z1274 121),(R Z5837 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2541 121),Z7579,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4295 u51 51) u90 90),(R (R (R Z5361 u36 36) u60 60) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5408 u51 51) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,Z2665,Z4465⟩,⟨⟨Z453,(R (R Z5523 u36 36) u107 107),Z453,Z453⟩,⟨(R u1 Z1672 1),Z6260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z3118 u116 116),(R Z4834 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5649,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,Z3449,(R (R Z4993 u36 36) u107 107)⟩,⟨⟨Z1088,(R (R (R Z5756 u51 51) u106 106) u107 107),Z1088,Z1088⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7038,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3875,(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1497,Z6028,Z1497,Z1497⟩,(R u126 Z2807 126),(R (R Z4583 u60 60) u106 106)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5549 u60 60) u106 106),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,(R u126 Z3208 126),(R (R (R Z4863 u51 51) u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5670 u36 36) u60 60) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z6708,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3563,(R Z5020 u106 106)⟩,⟨⟨Z1126,(R (R Z5778 u50 50) u106 106),Z1126,Z1126⟩,⟨Z2430,(R Z7192 u28 28),Z2430,Z2430⟩,Z4067,Z5297⟩⟩,⟨⟨⟨Z291,(R Z5465 u106 106),Z291,Z291⟩,⟨(R Z1578 u23 23),Z6104,(R Z1578 u23 23),(R Z1578 u23 23)⟩,(R u56 (R u52 Z2897 52) 56),(R Z4713 u60 60)⟩,⟨⟨Z625,(R Z5582 u60 60),Z625,Z625⟩,⟨Z1853,Z6416,Z1853,Z1853⟩,(R u126 Z3291 126),(R (R Z4903 u60 60) u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z5691 u36 36) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,Z6767,Z2151,Z2151⟩,Z3611,(R (R Z5196 u36 36) u90 90)⟩,⟨⟨(R u20 Z1194 20),(R Z5817 u50 50),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2489,Z7428,Z2489,Z2489⟩,(R Z4215 u106 106),(R (R Z5340 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5497 u50 50) u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1633,Z6176,Z1633,Z1633⟩,(R u121 Z2960 121),(R Z4780 u76 76)⟩,⟨⟨(R u46 Z665 46),(R (R Z5611 u50 50) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1903,(R Z6494 u28 28),Z1903,Z1903⟩,Z3372,Z4959⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5716 u106 106),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6830,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3756,Z5231⟩,⟨⟨(R u121 Z1280 121),(R Z5842 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2548 121),Z7639,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4353,(R (R Z5371 u60 60) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19412 ok19412)
