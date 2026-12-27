import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s42831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 936857586492899398) (lf 57349)) (node (lf 10805829789) (lf 1035953265466703883) (lf 10805829789) (lf 10805829789)) (node (lf 7896134315035445444742) (lf 9150539929242110165056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 120960776274080) (lf 6493947545257412608012) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 110510650499205) (lf 3441003) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 8633995046589074866204) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 8486466160781729382484) (lf 51132458639373) (lf 51132458639373)) (node (lf 136354878750920) (lf 7674566191972782178324) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5436219409) (lf 105557411561483) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 116554273030184) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712273) (lf 7305577260705321746440) (lf 1712273) (lf 1712273)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091))) (node (node (lf 1261056275651919880) (lf 1026926274868150283) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691389105) (lf 9150611975841031946284) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076798002144061472918) (lf 828759097586614280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3490121) (lf 8191246189211708604484) (lf 1597573)) (node (lf 11476983971) (lf 918820090991149084) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 7822338331533634011208) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8634112179769926238370) (lf 7969741114352389636108) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1116978477548650524) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 1117010363385856086) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458690218) (lf 7674728321559367811092) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 128652189450280) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 7379517379178834346028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 7674521149379438624776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 7231844337501482516506) (lf 974951) (lf 974951))) (node (node (lf 51129505521677) (lf 109960223211592) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 8486403093894271664182) (lf 13624713411) (lf 13624713411)) (node (lf 14564384969) (lf 7674701293364533772296) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 7969786164642314584102) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781623065464292442182) (lf 1409392645)) (node (lf 56627600613411) (lf 9150359765465805717532) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564335817) (lf 9150548940839411433544) (lf 14564335817) (lf 14564335817)) (node (lf 1062975421309026468) (lf 972878683977744396) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1116987273641295912) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 9150639029324633423974) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 7231844335302459260950) (lf 1941733) (lf 1941733))) (node (node (lf 10537312403) (lf 94564040146955) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 828750301493461000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 7969732118148251156512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084564) (lf 1035940071326973963) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 8486466144289054965814) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869901) (lf 8191291192222633558024) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 8486367050803601473564) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 8412679180088710447180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 7010438369321756573716) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433735) (lf 900805696441352220) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1053947873035026472) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 828739306377019400) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407411994831) (lf 7674593214670058078230) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 819742003734659206) (lf 100064618561590) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 954857685043019820) (lf 4362592303) (lf 4362592303)) (node (lf 135804653084887) (lf 8781388844198808289288) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162371) (lf 7969876233336327274528) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 117656804606038) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 8412616123096857378880) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 7674512144379207122956) (lf 14967038111) (lf 14967038111)) (node (lf 3440941) (lf 7969876242132420296752) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 936859785516154954) (lf 548871)) (node (lf 12953329821) (lf 1117018061242564708) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 8634040102376557953088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181492323) (lf 7969687071156861091852) (lf 7181492323) (lf 7181492323))) (node (node (lf 109960357789828) (lf 3342701) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 1035944469373599828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475754) (lf 6493992585651732906004) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14026940557) (lf 112155286634507) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 1026938369496236072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 8191020976244990836744) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 8191237156723686408214) (lf 2023651) (lf 2023651))) (node (node (lf 10404098780955983101962) (lf 1035933476740448320) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194036617376) (lf 7527136373262611120182) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66526426882133) (lf 7453277314084833198088) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3293515) (lf 7969930296323065118788) (lf 1204363)) (node (lf 1351717) (lf 1035913683047612444) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8486421118188385828936) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426148) (lf 7969759128750899150860) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8634112140179386712092) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 8634112172065223917654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8191246162823429537812) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 819749699241558060) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8412535047308448284716) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237843) (lf 6051225685288554807304) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 7969741122048971030554) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663780156267462668) (lf 1035937872303685643) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 918834385582129206) (lf 14161600707) (lf 14161600707)) (node (lf 16711885013) (lf 7674728314962298044424) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 7822239228152575868956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 8486529204579442917448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 65427854647335) (lf 7674737324360576057356) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 954863182198259752) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 792710508083281932) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 1035922481355735084) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 8412616112101741101100) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775720983) (lf 7969714090555602108424) (lf 52232775720983) (lf 52232775720983)) (node (lf 16711884985) (lf 7305658338692754096160) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302559) (lf 1117004865827602443) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1035927976699183158) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 5534689831825006821388) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 8191291208715307974694) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 1333088032240467976) (lf 7822320292945868685340) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 1026932871938129996) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 7674521155976508391444) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 963856087935844363) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 963880277192015912) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513254010252492816) (lf 7674476113383164837896) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958097) (lf 7969759134248457289750) (lf 1958097) (lf 1958097))) (node (node (lf 7896026205551422750854) (lf 900825487650652224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 9150539918246993887276) (lf 12953575599) (lf 12953575599)) (node (lf 135804250415255) (lf 7231871349203642138632) (lf 135804250415255) (lf 135804250415255)) (node (lf 3252619) (lf 7674737335355692335136) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1053959967663112203) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 7822338327135587500096) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967087265) (lf 5682272791614206427148) (lf 14967087265) (lf 14967087265)) (node (lf 3211569) (lf 8781541988576371720240) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7674728344649111994430) (lf 286739)) (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1053947873035239488) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772459235) (lf 7674566187574735667212) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 963856088204754972) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8634103163766457532500) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245291) (lf 7969741118750436147220) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879587985) (lf 6040125447) (lf 11879587985) (lf 11879587985)) (node (lf 1507476) (lf 126450683035688) (lf 1507476) (lf 1507476)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 8191246163922941165590) (lf 991349) (lf 991349))) (node (node (lf 10537361555) (lf 918844284206678088) (lf 10537361555) (lf 10537361555)) (node (lf 106115221553312) (lf 8412580088802280210486) (lf 106115221553312) (lf 106115221553312)) (node (lf 8120901719) (lf 882806691161735176) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 7969930278730879074340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3457357) (lf 7674755370644922777670) (lf 1597587)) (node (lf 15369281699) (lf 7379472334386467536924) (lf 15369281699) (lf 15369281699)) (node (lf 14564270279) (lf 954873078205808712) (lf 14564270279) (lf 14564270279)) (node (lf 15906676963) (lf 7453277316283856453644) (lf 15906676963) (lf 15906676963))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 864785690750451752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1053967664244621402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 8191291198819703324692) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 900814488306286603) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7231817306008113594376) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 7969786158045244817434) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682651) (lf 1117002667811340360) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 7896161326730020814902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909840411) (lf 7453376393276635529224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 1071957877524906022) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427555) (lf 8633895967397272535068) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 9150639012831959007304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911075) (lf 8781559983183671934988) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187979) (lf 126452897726475) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 5460866824533992112136) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 7305649325995941199894) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3691175955) (lf 1116987274648551468) (lf 3691175955) (lf 3691175955)) (node (lf 12752076954) (lf 7822338316140471222316) (lf 12752076954) (lf 12752076954)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 7969786161343779700768) (lf 761917) (lf 761917))) (node (node (lf 6375612447) (lf 1026937269984591883) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 9150611981338590085174) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 7674737340853250474026) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8486403079600620503068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 8486529206778466173004) (lf 59928551710789) (lf 59928551710789)) (node (lf 15504023753) (lf 7231817312605183361044) (lf 15504023753) (lf 15504023753))) (node (node (lf 2214731789) (lf 1026906486276390940) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 1053952271081603112) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712335) (lf 5903624711100845686792) (lf 1712335) (lf 1712335)) (node (lf 15906513073) (lf 7969786155846221561878) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214780937) (lf 918839882200645643) (lf 2214780937) (lf 2214780937)) (node (lf 12819292319) (lf 8634040091381441675308) (lf 12819292319) (lf 12819292319)) (node (lf 135804653068487) (lf 7969741112153366380552) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 125351037190155) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 8486421113790339317824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14832836817) (lf 828744804203675660) (lf 14832836817) (lf 14832836817)) (node (lf 3359031) (lf 8781623053369664536624) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7969885257028256448574) (lf 1106053)) (node (lf 6644097059) (lf 774704900767809564) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852101) (lf 9150611986836148224064) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007363) (lf 6494001588452941152268) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 9150548916650155622428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 9150639019429028773972) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 972878684514615316) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1117018059967332392) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 7969930271034297679894) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 954873077803057163) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 8120901705) (lf 972878683709308936) (lf 8120901705) (lf 8120901705)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7969930297422576746566) (lf 872488965)) (node (lf 15369281669) (lf 774704903854850076) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 9150539933640156676168) (lf 14027399365) (lf 14027399365)) (node (lf 15906676933) (lf 882806691430170636) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 963864884028997672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1117021358502264922) (lf 5436465223) (lf 5436465223)) (node (lf 1941739) (lf 7674539171474529533974) (lf 1941739) (lf 1941739))) (node (node (lf 5704425491) (lf 954857684640038923) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974287311014) (lf 8412580083304722071596) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330671253) (lf 7969687068957837836296) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028512710705334) (lf 7969885237237047148570) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521223348365) (lf 112156226453515) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 8634031089679745056822) (lf 55531042054213) (lf 55531042054213)) (node (lf 12765561280206010400794) (lf 8781541966586139164680) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522845) (lf 8191237165519779430438) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7822284264148849655836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 8486457149184428113996) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911047) (lf 6124994653782087483412) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695889) (lf 774704900767711243) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 963875879145439272) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 6051162634893771505672) (lf 14966972615) (lf 14966972615)) (node (lf 16040943823) (lf 6494001593950499291158) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 918834388602028086) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 8486421102795223040044) (lf 4362575901) (lf 4362575901)) (node (lf 122610110882003) (lf 7453223270889304653832) (lf 122610110882003) (lf 122610110882003)) (node (lf 7449862207) (lf 972878685319921696) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228112407) (lf 1053958868151468043) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 7010429357724455305228) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 7231979457584931782704) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899020805) (lf 3424615) (lf 4899020805) (lf 4899020805)) (node (lf 11611234467) (lf 7896125283639350624284) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162629) (lf 9150621000632472748108) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040037) (lf 6493974571253223391252) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 1116978478555529244) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1026932871938015272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027432081) (lf 6493920521460625080328) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 891813891356016662) (lf 958547) (lf 958547))) (node (node (lf 5972959253) (lf 963875879145439243) (lf 5972959253) (lf 5972959253)) (node (lf 1441187619047702576) (lf 1053936877918961708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076798002144061571270) (lf 7305676339897124077576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529))) (node (node (lf 4362346527) (lf 136347495645191) (lf 4362346527) (lf 4362346527)) (node (lf 127007486189767) (lf 954868680159297600) (lf 127007486189767) (lf 127007486189767)) (node (lf 122060556402896) (lf 7674521151578461880332) (lf 122060556402896) (lf 122060556402896)) (node (lf 3277119) (lf 936856486981271620) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 972886383511928902) (lf 90117)) (node (lf 12953329823) (lf 1053967664244621323) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 963875879414054976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683))) (node (node (lf 79174032212100) (lf 3457387) (lf 79174032212100) (lf 79174032212100)) (node (lf 15771984035) (lf 9150503880653881835548) (lf 15771984035) (lf 15771984035)) (node (lf 59928551661581) (lf 8634040113371674230868) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 109960223064104) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1026937269984591912) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7453367393773962166294) (lf 811059) (lf 811059))) (node (node (lf 1261056276323024904) (lf 1026926277485690944) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691389089) (lf 9150620983040286703660) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076798001593970114710) (lf 7010555456314998652936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 7453277329477995986980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3162443) (lf 8781541999571487998020) (lf 1204359)) (node (lf 15235080355) (lf 954848888546983964) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039078920) (lf 7896125307828606435400) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876069) (lf 8191102043237306908684) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8486529180390187106332) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8486529212276024311894) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 7969876226739257507860) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422740499) (lf 136348502523944) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 7969669054559328321544) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 7969714100451206758426) (lf 974935) (lf 974935))) (node (node (lf 85835946946058649289785356) (lf 1026930675263766600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14161584323) (lf 8633977046484216512566) (lf 14161584323) (lf 14161584323)) (node (lf 16711885015) (lf 7969849198544423469064) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 855785095410728998) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 8191291228506517274698) (lf 2483134469)) (node (lf 56628540153895) (lf 7084369465202851627036) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013001) (lf 1026930672914874440) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 864791188308672552) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 666607519493423112) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 7305631311597431685142) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670547) (lf 1026915282100977708) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 7822320301741961707564) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573102740) (lf 7231844327605877866504) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 206716307144792) (lf 6494001599448057430048) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 990879889489084556) (lf 1053954470104891403) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 8634040096878999814198) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869853) (lf 8781587002582412951560) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7969903258232626429990) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 8633941003393546321948) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 8486466156383682871372) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407143526599) (lf 7231799298206673846292) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 918820094950866972) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1116998268757737512) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 7231754255613330292744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1076488969238724782) (lf 7969741119849947774998) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963857191810515078) (lf 1035927978913873974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 8412670155297269645356) (lf 4362592287) (lf 4362592287)) (node (lf 122610110881943) (lf 6272640657369000624136) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 8191237162221244547104) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 1026938369496236043) (lf 12819112095) (lf 12819112095)) (node (lf 47833655337027) (lf 8486403099391829803072) (lf 47833655337027) (lf 47833655337027)) (node (lf 122609909481630) (lf 7969660049559096819724) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 8191237171017337569328) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 972891881070067792) (lf 155659)) (node (lf 12953329809) (lf 1053968763756265483) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 9150548936441364922432) (lf 1646665) (lf 1646665)) (node (lf 6913024067) (lf 7231844329804901122060) (lf 6913024067) (lf 6913024067))) (node (node (lf 109960827576454) (lf 3162479) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1053958868151517268) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 6494001592850987663380) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10805715081) (lf 116557292929064) (lf 10805715081) (lf 10805715081)) (node (lf 1378131176212152338) (lf 1035945568885194792) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 6107619411) (lf 8781316786604770230280) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 8781532967083465801750) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1053947873035026443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 7822284278442500816950) (lf 106115624272048) (lf 106115624272048)) (node (lf 5973401685) (lf 7674638242969750470664) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 7969876235535350530084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3342667) (lf 8191291225207982391364) (lf 1335435)) (node (lf 55528357437477) (lf 1053928081825529884) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 8633995070778330677320) (lf 110514274869385) (lf 110514274869385)) (node (lf 13134604253569890156580) (lf 828759097855049740) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 9150620974244193681436) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 9150621006130030886998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 7674755343157132083220) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8633895976193365557292) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530389) (lf 6125012661583527231496) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 1053952273028038728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 8412634131997808754742) (lf 15235342531) (lf 15235342531)) (node (lf 16711885001) (lf 7969876220142187741192) (lf 16711885001) (lf 16711885001)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 7896026204447548293148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8634103157169387765832) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219142) (lf 7969885229540465754124) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647199) (lf 9060024331) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 100061598367784) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 101164465954828) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 6272631657866327261206) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 8486403088396713525292) (lf 12819194011) (lf 12819194011)) (node (lf 48934106488855) (lf 8191075019440519381000) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708208312) (lf 7674593220167616217120) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214846491) (lf 963886877550231636) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 1053942375477100598) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810645) (lf 5682263784414951669772) (lf 1810645) (lf 1810645)) (node (lf 3375401) (lf 8191327237512327004198) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508168) (lf 7896107269240841109532) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921925) (lf 1035940071327088716) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 7969669061156398088212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581133446) (lf 85767946993675) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 109957203165224) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010118275088) (lf 7969624018563054534664) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1958065) (lf 828759098526138390) (lf 1958065) (lf 1958065))) (node (node (lf 2214780949) (lf 900825483422728203) (lf 2214780949) (lf 2214780949)) (node (lf 12953575583) (lf 963864884297777196) (lf 12953575583) (lf 12953575583)) (node (lf 122609976631495) (lf 7305658325498614562824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 7969885240535582031904) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1053959969877868630) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 7896125303430559924288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967054545) (lf 6051207673089068548108) (lf 14967054545) (lf 14967054545)) (node (lf 3244337) (lf 7969903263730184568880) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7969876249829001691198) (lf 548883)) (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1116998268757950528) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789635) (lf 7969714092754625363980) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 33538393350157) (lf 8412679153700431380508) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849541) (lf 9150611997831264501844) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900334283) (lf 8191102047635353419796) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14027071633) (lf 6040125451) (lf 14027071633) (lf 14027071633)) (node (lf 12349374612) (lf 128649974726696) (lf 12349374612) (lf 12349374612)) (node (lf 14430134467) (lf 6272568599774962565128) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 8781541974282720559126) (lf 958565) (lf 958565))) (node (node (lf 10671579283) (lf 918844280247222283) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 8486367065097252634678) (lf 1597507) (lf 1597507)) (node (lf 66526426865737) (lf 891813890416492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3490125) (lf 7969903275824812474438) (lf 1597603)) (node (lf 11611185285) (lf 7527046286976412385308) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 8412670170690432434248) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369789637) (lf 7674638245168773726220) (lf 15369789637) (lf 15369789637))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 900814488306286632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1117018059967332442) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 8191327227616722354196) (lf 7315693613) (lf 7315693613))) (node (node (lf 945840594210685075) (lf 900814492802809900) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802505322647) (lf 7822284272944942678060) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237829) (lf 7305604282303086018568) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 954875280248963148) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 954863182601158710) (lf 1613893) (lf 1613893)) (node (lf 12765570287955625001034) (lf 7674737322161552801800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3391773) (lf 7305793449980110340134) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 7896161338824648720460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007367) (lf 7969930265536739541004) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187975) (lf 85770966990876) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 900825483422728232) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 5534653800828964536328) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 7453223278585886048278) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838659603) (lf 1116987273641295883) (lf 5838659603) (lf 5838659603)) (node (lf 1392794) (lf 7896125292435443646508) (lf 1392794) (lf 1392794)) (node (lf 65426780905495) (lf 828752500516749320) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711431637323710524) (lf 855785095008075808) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 8634112154473037873206) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832803997) (lf 6272559594774731063308) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 882806693846089776) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616842) (lf 8633977032190565351452) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 42336231399437) (lf 8634103159368411021388) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 7453178241490100633620) (lf 2040039) (lf 2040039))) (node (node (lf 3288473613) (lf 1035913685262712860) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1117002666804314152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027432137) (lf 6051198663690790535176) (lf 14027432137) (lf 14027432137)) (node (lf 1712305) (lf 8781442895090918227990) (lf 1712305) (lf 1712305))) (node (node (lf 5972959255) (lf 954868683179196480) (lf 5972959255) (lf 5972959255)) (node (lf 864796144030826654) (lf 9150548925446248644652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122609976533143) (lf 8191102041038283653128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 125353654517850) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8633995066380284166208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832836769) (lf 7231799293808627335180) (lf 14832836769) (lf 14832836769)) (node (lf 3408183) (lf 882809992917844030) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7453376426261984362564) (lf 1138821)) (node (lf 11208532131) (lf 819740897712603164) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8634112159970596012096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 1026906483659063324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 1026938369496268886) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411765419) (lf 7969849205141493235732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 126450682626059) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1117019159478976552) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076869) (lf 7231799291609604079624) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 8191291199919214952470) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 963880277192015879) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 7822320307239519846454) (lf 5570617411) (lf 5570617411)) (node (lf 14564384981) (lf 1071957875511640072) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 7010555472807673069606) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 8191291226307494019142) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8412490002516081475612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 8412679177889687191624) (lf 14564270277) (lf 14564270277)) (node (lf 15906676901) (lf 891813890684928012) (lf 15906676901) (lf 15906676901))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 94564040146984) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8634112179761805312100) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 6125039690877872898070) (lf 15906726117) (lf 15906726117))) (node (node (lf 1946329093) (lf 963864887317676076) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974287310998) (lf 8486367059599694495788) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990910679573217476) (lf 6051252706886319079432) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 7969903251635556663322) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 1026932871938015239) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 9150539923744552026166) (lf 55531042086981) (lf 55531042086981)) (node (lf 12765570287405265141786) (lf 7674755336560062316552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 7453376409769309945894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 7896071240443822080028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 8634031101774372962380) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911015) (lf 6272568606372032331796) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433739) (lf 819740897712504843) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 105559156588584) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 6124949611188743929864) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 828753600967917590) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279781031942) (lf 954863185621057590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 8633995055385167888428) (lf 4094009373) (lf 4094009373)) (node (lf 119311441748167) (lf 7674584199774221926408) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652382) (lf 7305793446681575456800) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 7822320312737077985344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 7231790286609372577804) (lf 6376087583) (lf 6376087583)) (node (lf 3326251) (lf 7969849220534656024624) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2751602697) (lf 3457383) (lf 2751602697) (lf 2751602697)) (node (lf 129204227498147) (lf 918820091930968092) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 9150639015030982262860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876169) (lf 828750302298767380) (lf 1876169) (lf 1876169))) (node (node (lf 5435957257) (lf 1116978477548142603) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 1053954470104891432) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712329) (lf 828743704423596040) (lf 1712329) (lf 1712329)) (node (lf 958515) (lf 936849887629803542) (lf 958515) (lf 958515))) (node (node (lf 5972860937) (lf 963875882702389312) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047702560) (lf 1116987273641672748) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8191327264458147414166) (lf 7674611221371986198536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 136348502523994) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 8412670166292385923136) (lf 127008023060679) (lf 127008023060679)) (node (lf 122060556402848) (lf 7969669056758351577100) (lf 122060556402848) (lf 122060556402848)) (node (lf 3309887) (lf 972885284000301124) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 999907981276201030) (lf 286725)) (node (lf 106113677893777) (lf 1117018060974129252) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466154191170060422) (lf 8412679173491640680512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483))) (node (node (lf 900799099506311300) (lf 3506539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 7896161312436369653788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 9150548947436481200212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076604459) (lf 8191075026037589147668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 109955994943499) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 1053958868151468072) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987))) (node (node (lf 1261056276323008520) (lf 1035933476472012864) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691323553) (lf 9150638997438796218412) (lf 106115691323553) (lf 106115691323553)) (node (lf 1777753) (lf 7231916385199915925512) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7674755369545411149892) (lf 1335431)) (node (lf 15235113123) (lf 85767947091996) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 918844281186779208) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930162274341) (lf 6494019602851450667020) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8634103132980131954716) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 8634103164865969160278) (lf 121509793800333) (lf 121509793800333)) (node (lf 1062978719843958954) (lf 7674737328758622568468) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 136347495235595) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 7822239236948668891180) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 8781325793804024987656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 828753601236353050) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736280084) (lf 1026930675532202056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 136903762043081) (lf 7305793433487435923464) (lf 136903762043081) (lf 136903762043081)) (node (lf 3490073) (lf 882806693175001126) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8191327257303536304202) (lf 4630618117)) (node (lf 56628003266595) (lf 7379517370382741323804) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399305) (lf 1053952271081750600) (lf 14027399305) (lf 14027399305)) (node (lf 56631493189671) (lf 7674728317161321299980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 3473791) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 900819985864507432) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 909801899371872264) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 7674566193072293806102) (lf 1941677) (lf 1941677))) (node (node (lf 14295408787) (lf 1026915279751708683) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 7896107278036934131756) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761367) (lf 7305631303900850290696) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 828753601639006240) (lf 16712130777) (lf 16712130777))) (node (node (lf 990878240020267148) (lf 1117004865827602439) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820749) (lf 8191327221019652587528) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 8191264187117543702566) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 9150449837458353291292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053954476615417994) (lf 8634040108973627719756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 127008828350631) (lf 7305586274501646270484) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 954848891969896476) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 918844280247222312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 7305541231908302716936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958125) (lf 8191102048734865047574) (lf 1958125) (lf 1958125))) (node (node (lf 963870385950048390) (lf 1035927976698888203) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732417495893667069982) (lf 8486457131592242069548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135804250415303) (lf 6494001586253917896712) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 8781532972581023940640) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 1035945571099918422) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 8633977051981774651456) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967087321) (lf 8191020978444014092300) (lf 14967087321) (lf 14967087321)) (node (lf 3522861) (lf 7674737344151785357360) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7305793463174249873470) (lf 286731)) (node (lf 864779649745649808) (lf 1117019160485757030) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 1026926274868363328) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913024035) (lf 7305631306099873546252) (lf 6913024035) (lf 6913024035))) (node (node (lf 109960827576452) (lf 3244399) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538124898341) (lf 8634031075386093895708) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 1117009263874228308) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355929156955920744490) (lf 828753600833699860) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879456905) (lf 116553870016523) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 1117010363385823272) (lf 12416491669) (lf 12416491669)) (node (lf 14430150867) (lf 5903633718300100444168) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033136959498) (lf 1116998269764829248) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272032) (lf 7896071254737473241142) (lf 106115624272032) (lf 106115624272032)) (node (lf 66526426882121) (lf 7969786148149640167432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3375437) (lf 8191327254005001420868) (lf 1597579)) (node (lf 10773096719422698307588) (lf 1116978477548240924) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013063) (lf 9150503904843137646664) (lf 119311039013063) (lf 119311039013063)) (node (lf 107598678076771388835266596) (lf 7231916387398939181068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 9150638988642703196188) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9150639020528540401750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 7969903248337021779988) (lf 7315742797) (lf 7315742797))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9150404810258172526636) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 6272586614173472079880) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 7231889373497756303386) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 1053952271081603083) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8633995060882726027318) (lf 14161633475) (lf 14161633475)) (node (lf 1117012018962530504) (lf 8191237149027105013768) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 819740900128636956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 9150611991234194735176) (lf 58829040083011) (lf 58829040083011)) (node (lf 13208400242012121219110) (lf 7674755338759085572108) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647215) (lf 100064618266635) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1026920777309929512) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1071944680097038368) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 6493992586751244533782) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 1053936879865249836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1556650) (lf 8633977040986658373676) (lf 1556650) (lf 1556650)) (node (lf 52232641470535) (lf 6125057697579801018376) (lf 52232641470535) (lf 52232641470535)) (node (lf 893021) (lf 7969741125347505913888) (lf 893021) (lf 893021))) (node (node (lf 2214846487) (lf 116554273030155) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1116992771199811638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810637) (lf 5903624713299868942348) (lf 1810637) (lf 1810637)) (node (lf 3408169) (lf 7969786166841337839658) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 900805693421453340) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921869) (lf 1053954470105006156) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 1026906486007955484) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1026930672914726952) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 5534689829625983565832) (lf 14027448525) (lf 14027448525)) (node (lf 1941713) (lf 7305703369191469744150) (lf 1941713) (lf 1941713))) (node (node (lf 1543675913) (lf 900825487919087680) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372703) (lf 8412679162496524402732) (lf 106115691372703) (lf 106115691372703)) (node (lf 122609976631447) (lf 7453232278088559411208) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326211) (lf 8781541979780278698016) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 918839883140268096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967054497) (lf 6272568601973985820684) (lf 14967054497) (lf 14967054497)) (node (lf 3309873) (lf 7969930285327948841008) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 8781532989073698357310) (lf 548899)) (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 6493992581253686394892) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 59926672416781) (lf 8486466129995403804700) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 8634112170965712289876) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900137643) (lf 7969759133148945661972) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 125353386082344) (lf 14027202705) (lf 14027202705)) (node (lf 1343636) (lf 136347495645224) (lf 1343636) (lf 1343636)) (node (lf 14430134419) (lf 6493929528659879837704) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 7674755344256643710998) (lf 958549) (lf 958549))) (node (node (lf 711654513434574986) (lf 954873077803057159) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 8633941017687197483062) (lf 4765294659) (lf 4765294659)) (node (lf 5973385289) (lf 909828288926007304) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 7231889380094826070054) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 8191264204709729747014) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 13490512009) (lf 8486457146985404858440) (lf 13490512009) (lf 13490512009)) (node (lf 15369789605) (lf 7969786150348663422988) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 918828887084204072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1053968763756265562) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 8781623037976501747732) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 918828891043889196) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237781) (lf 7453178234893030866952) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 999900282681540634) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 954875276826345483) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 8412670160794827784246) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765570287955625000986) (lf 7969885227341442498568) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3440925) (lf 7674728331454972461094) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 7379562406379015110684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 954875277229064268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504007335) (lf 5903633724897170210836) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302673) (lf 85764591550475) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 918839882200645672) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 5682227753418909384712) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7674584207470803320854) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691241495) (lf 1116987274916986924) (lf 3691241495) (lf 3691241495)) (node (lf 12752076954) (lf 918828888023990316) (lf 12752076954) (lf 12752076954)) (node (lf 103367511432038939215151174) (lf 7231862342004387381256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 882806692772347936) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 9150620988537844842550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 891813893100847152) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293829) (lf 3359079) (lf 22541129293829) (lf 22541129293829)) (node (lf 10994736874783047434250) (lf 9150485866255372320796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551710733) (lf 9150611993433217990732) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892553) (lf 7969687075554907602964) (lf 1892553) (lf 1892553))) (node (node (lf 5435957261) (lf 1035913683047514123) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 954875276826345512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 6124985639985762959368) (lf 14027432137) (lf 14027432137)) (node (lf 130857723101360) (lf 855785094336987158) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5972877321) (lf 954868679756480523) (lf 5972877321) (lf 5972877321)) (node (lf 1581121) (lf 1026915279752085548) (lf 1581121) (lf 1581121)) (node (lf 135804653068439) (lf 6494019600652427411464) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 2214846493) (lf 126450683035659) (lf 2214846493) (lf 2214846493)) (node (lf 118210990497987) (lf 9150503900445091135552) (lf 118210990497987) (lf 118210990497987)) (node (lf 14832771233) (lf 7305586270103599759372) (lf 14832771233) (lf 14832771233)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7674737355146901635140) (lf 1204357)) (node (lf 11476967587) (lf 864776894657396764) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772442819) (lf 7305658327697637818380) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 1035913683048022044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1035945568885227606) (lf 130306155323589) (lf 130306155323589)) (node (lf 129207851638955) (lf 7305793440084505690132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 126453166161960) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1117021358502264872) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 7305586267904576503816) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 8781587010278994346006) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 963880280480464968) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 7896107283534492270646) (lf 6644359235) (lf 6644359235)) (node (lf 119311441764553) (lf 7231979435594699227144) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 8781587036667273412678) (lf 2483101701)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8486466154184659615816) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 909828289194442764) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1026915279751708712) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 15906726093) (lf 6493974572352735019030) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704491029) (lf 963864884028997643) (lf 5704491029) (lf 5704491029)) (node (lf 1107986675685179542) (lf 8633941012189639344172) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 990910679573217428) (lf 6125039683181291503624) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583256) (lf 6125057710773940551712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682637) (lf 1026932874287022156) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 963870381855916086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810525) (lf 7969903241739952013320) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 7674737338654227218470) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 864776896402423836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 9150539935839179931724) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781959) (lf 6493929535256949604372) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 864776899422322716) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1026926274868150312) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 6272523563778688778248) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7231871356900223533078) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782145171) (lf 954863182198259723) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 119311441748119) (lf 7969732104954111623176) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652350) (lf 7453367399271520305184) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 7896107289032050409536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12913148743045081579550) (lf 7305577262904345001996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 7305793455477668479024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899282953) (lf 3359083) (lf 4899282953) (lf 4899282953)) (node (lf 15772000427) (lf 8412634117704157593628) (lf 15772000427) (lf 15772000427)) (node (lf 51132727140365) (lf 963886874530332756) (lf 51132727140365) (lf 51132727140365)) (node (lf 16711983305) (lf 7231844334202947633172) (lf 16711983305) (lf 16711983305))) (node (node (lf 3288604689) (lf 94560953106443) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1117004865827602472) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7010429355525432049672) (lf 14027399313) (lf 14027399313)) (node (lf 974947) (lf 972878684648833046) (lf 974947) (lf 974947))) (node (node (lf 5972959241) (lf 105559156588555) (lf 5972959241) (lf 5972959241)) (node (lf 1441187619047604256) (lf 8486529189186280128556) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076798002144061571222) (lf 7969759126551875895304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 35736342732817) (lf 136347495645195) (lf 35736342732817) (lf 35736342732817)) (node (lf 127008023044291) (lf 8486457142587358347328) (lf 127008023044291) (lf 127008023044291)) (node (lf 122060556337312) (lf 6125012663782550487052) (lf 122060556337312) (lf 122060556337312)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 1071965575314260038) (lf 548869)) (node (lf 10805813393) (lf 1117018059967332363) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093574) (lf 8486466149786613104704) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939))) (node (node (lf 900799099506311300) (lf 3539307) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 954848888949997596) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1026937269984641108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475786) (lf 6125057704176870785044) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879456909) (lf 112159246352424) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 1117009263874179112) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (node (lf 13651122103079349665842) (lf 7969876227838769135638) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269787) (lf 1035933474257109003) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 7379562420672666271798) (lf 106115288670369) (lf 106115288670369)) (node (lf 48934106603593) (lf 7305703361494888349704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 7305793448880598712356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7969903274725300846660) (lf 1597575)) (node (lf 1017906985415508131) (lf 1026906483658653724) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 119310502125765) (lf 8412634141893413404744) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418382426180) (lf 7453250294686092181516) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 9150611998930776129622) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071985919098699946) (lf 7969885233938512265236) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 136348770959400) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 819749696221659180) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 5903651732698609958920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 7305658335394219212826) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280076) (lf 1035937874518523976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 7822338321638029361206) (lf 13624729795) (lf 13624729795)) (node (lf 14564368585) (lf 7453367386077380771848) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 891813892429758502) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 8781623067663315697738) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7527091322972686172188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 1117002666804461640) (lf 14564270217) (lf 14564270217)) (node (lf 61029808136231) (lf 7969876222341210996748) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 3506559) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 918834384642424872) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 666609718516678668) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312389) (lf 1026915282369413164) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 900814489514475564) (lf 16711688377) (lf 16711688377)) (node (lf 52232775721031) (lf 7674566185375712411656) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130745) (lf 7231871362397781671968) (lf 16712130745) (lf 16712130745))) (node (node (lf 990879889489035404) (lf 1117004866834595916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 1026920777310224438) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 8781623031379431981064) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 7969930279830390702118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 7527172387765978988572) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1053955576127045770) (lf 9150548943038434689100) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805726941383) (lf 7453160227091591118868) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 954848888546885643) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 954873077803057192) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 7453115184498247565320) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040960177) (lf 6494019608349008805910) (lf 16040960177) (lf 16040960177))) (node (node (lf 963870386419851398) (lf 1116992772206690358) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 8634031084182186917932) (lf 12953575607) (lf 12953575607)) (node (lf 119311441649815) (lf 828753600028393480) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 7453376406470775062560) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 1035945568885194763) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 9150485886046581620800) (lf 56630687883331) (lf 56630687883331)) (node (lf 14967087313) (lf 8781316788803793485836) (lf 14967087313) (lf 14967087313)) (node (lf 3178801) (lf 7969885249331675054128) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7453367415764194721854) (lf 548875)) (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1035933474257322048) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023779) (lf 7453205258689818394636) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 8486529211176512684116) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355938164155175485482) (lf 7305658332095684329492) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 117656804573224) (lf 14026940553) (lf 14026940553)) (node (lf 1507492) (lf 125351037190184) (lf 1507492) (lf 1507492)) (node (lf 14295916739) (lf 6051207670890045292552) (lf 14295916739) (lf 14295916739)) (node (lf 16510632146) (lf 7969885235038023893014) (lf 16510632146) (lf 16510632146))) (node (node (lf 10671595675) (lf 1116998268757737483) (lf 10671595675) (lf 10671595675)) (node (lf 106115624206496) (lf 864791190053584950) (lf 106115624206496) (lf 106115624206496)) (node (lf 5973401673) (lf 855785093397463048) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8781623064364780814404) (lf 1335443)) (node (lf 11611185315) (lf 6715389547731715719196) (lf 11611185315) (lf 11611185315)) (node (lf 14027399367) (lf 7896161336625625464904) (lf 14027399367) (lf 14027399367)) (node (lf 13134604257418382180388) (lf 7305703363693911605260) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 819749693805658152) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1035953265466703962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 7969930269934786052116) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 900814492534374444) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7379562415175108132908) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330785941) (lf 6493947543058389352456) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 7969759136447480545306) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 1053952273296474184) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 52233044189259) (lf 8781532959386884407304) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 9150620998433449492552) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 7969903243938975268876) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81605370723245044590002182) (lf 117656804573195) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1053942375476805672) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1071961172771455038) (lf 14966989007) (lf 14966989007)) (node (lf 7449960551) (lf 7231862349700968775702) (lf 7449960551) (lf 7449960551))) (node (node (lf 1237015) (lf 1053936880133685292) (lf 1237015) (lf 1237015)) (node (lf 1556634) (lf 9150485875051465343020) (lf 1556634) (lf 1556634)) (node (lf 47834326425623) (lf 6272631650169745866760) (lf 47834326425623) (lf 47834326425623)) (node (lf 892989) (lf 8191102054232423186464) (lf 892989) (lf 892989))) (node (node (lf 4228128799) (lf 1026937272333533268) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 8634103147273783115830) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810589) (lf 6051198665889813790732) (lf 1810589) (lf 1810589)) (node (lf 3424553) (lf 7305793452179133595690) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8412616103305648078876) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1117004865827717196) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892581) (lf 8781325800401094754324) (lf 1892581) (lf 1892581))) (node (node (lf 1140957193) (lf 1026906483658555403) (lf 1140957193) (lf 1140957193)) (node (lf 26941055115281) (lf 1035937872303685672) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448521) (lf 5682263782215928414216) (lf 14027448521) (lf 14027448521)) (node (lf 1941681) (lf 7674638250666331865110) (lf 1941681) (lf 1941681))) (node (node (lf 5972877333) (lf 918839886160166976) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 8486466138791496826924) (lf 12819292335) (lf 12819292335)) (node (lf 118211661586583) (lf 7674593206973476683784) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 7969930276531855818784) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1117010363385823243) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 8412634137495366893632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14966988961) (lf 6493929530858903093260) (lf 14966988961) (lf 14966988961)) (node (lf 3195187) (lf 8191327243009885143088) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7674737351848366751806) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1117021359777448042) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 8634103152771341254720) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772475619) (lf 7969732107153134878732) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 90671650296583557193433100) (lf 8634040082585348653084) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7969786154746709934100) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 125351036780555) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349374612) (lf 1053967664244621352) (lf 12349374612) (lf 12349374612)) (node (lf 963886882651390098) (lf 828744803935240200) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023543) (lf 7969903249436533407766) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 954873081225707592) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 8120901717) (lf 936849886690279432) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3178833) (lf 8781560015069509140550) (lf 1089541)) (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 8634031099575349706824) (lf 119311039013061) (lf 119311039013061)) (node (lf 125909316706469) (lf 8781442889593360089100) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 954857684640038952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1117019159478976602) (lf 5436465227) (lf 5436465227)) (node (lf 13429720636300764741676) (lf 7305604289999667413014) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1946329107) (lf 954857688062918700) (lf 1946329107) (lf 1946329107)) (node (lf 855785096552431766) (lf 864785692495446060) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307415701) (lf 7674539163777948139528) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 7674728324857902694426) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 963882479503720524) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 8486457137089800208438) (lf 55530505183301) (lf 55530505183301)) (node (lf 12765570287955624935450) (lf 8191246156226359771144) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490077) (lf 7969876236634862157862) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 7527136358968959959068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 8412670172889455689804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577847527) (lf 6051207677487115059220) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433745) (lf 774704906874748956) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 954868679756480552) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 5903588682303826657288) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 7969732112650693017622) (lf 16040943847) (lf 16040943847))) (node (node (lf 5838725143) (lf 900819990092513334) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 8412634126500250615852) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1933532) (lf 891813892027105312) (lf 1933532) (lf 1933532))) (node (node (lf 6375596059) (lf 1053958870097805396) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 9150639002936354357302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 972878686393663536) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751537157) (lf 3408231) (lf 2751537157) (lf 2751537157)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 8634112166567665778764) (lf 51132727140421) (lf 51132727140421)) (node (lf 16711999689) (lf 6125039689778361270292) (lf 16711999689) (lf 16711999689))) (node (node (lf 2214731785) (lf 1053928081825431563) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 112156226453544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712333) (lf 6272559592575707807752) (lf 1712333) (lf 1712333)) (node (lf 958563) (lf 882806692101259286) (lf 958563) (lf 958563))) (node (node (lf 2214764553) (lf 963875882433953856) (lf 2214764553) (lf 2214764553)) (node (lf 35738356162593) (lf 1035922479141044268) (lf 35738356162593) (lf 35738356162593)) (node (lf 135804116066455) (lf 7231889363602151653384) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749213) (lf 128649974726667) (lf 35736342749213) (lf 35736342749213)) (node (lf 118211393167559) (lf 7896161332227578953792) (lf 118211393167559) (lf 118211393167559)) (node (lf 14564335777) (lf 7453160222693544607756) (lf 14564335777) (lf 14564335777)) (node (lf 3244351) (lf 909834889216999492) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 7969885260326791331908) (lf 1335429)) (node (lf 15235063971) (lf 900805692213231644) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 9150639008433912496192) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 1053928081825939484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 1053959967663145046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690250) (lf 7453367392674450538516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422724115) (lf 128649974317067) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 7453160220494521352200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 8781623039076013375510) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 963880280748900424) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8412616117599299239990) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043093) (lf 7305766411889671651336) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 7674638259462424887334) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 30239321546787) (lf 8633850931400998748188) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 8634040106774604464200) (lf 13490495625) (lf 13490495625)) (node (lf 130307497435301) (lf 936849886958714892) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1053936877918584872) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 828750302432985110) (lf 15906726061) (lf 15906726061))) (node (node (lf 5704425477) (lf 94567060422700) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974220062870) (lf 9150449846254446313516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 972894631594852500) (lf 6493974564656153624584) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716307161204) (lf 6493992592248802672672) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 121506572181645) (lf 1026932871938015243) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 8412679167994082541622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869909) (lf 7969930263337716285448) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 8412580074508629049372) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 963882476483821644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781927) (lf 828744804740546580) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302663) (lf 864776894657298443) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1035933474257109032) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 6493884492663606050824) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 963870384875814966) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 7896161321232462676012) (lf 4362592311) (lf 4362592311)) (node (lf 122610110881991) (lf 8191093033839028895752) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640521278) (lf 7674728328156437577760) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 900825484630753344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14967038159) (lf 7453151215494289850380) (lf 14967038159) (lf 14967038159)) (node (lf 3391789) (lf 7674728336952530599984) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 8486421093999130017820) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162573) (lf 8412679184486756958292) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040009) (lf 7305631310497920057364) (lf 2040009) (lf 2040009))) (node (node (lf 5436088337) (lf 100059182333963) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 963886874261880872) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 7231790284410349322248) (lf 14027399313) (lf 14027399313)) (node (lf 974931) (lf 7969849206241004863510) (lf 974931) (lf 974931))) (node (node (lf 1261056276323024916) (lf 1026926277217255488) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1441187618913386528) (lf 8634103141776224976940) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9076770979996205891734) (lf 8781415865796572561416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7010555471708161441828) (lf 3326217) (lf 3326217))) (node (node (lf 4362346513) (lf 136348770959450) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8634031095177303195712) (lf 127008023109831) (lf 127008023109831)) (node (lf 122060287901856) (lf 6272586616372495335436) (lf 122060287901856) (lf 122060287901856)) (node (lf 3375425) (lf 909835988728627270) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p42831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3606791bd0f19478e03180970ede46fa8f0c7a91029477e0cb820ca3bb430433651db8a8a178a8ecc06f085e198420351d78e2241628a6d14d019d44ce1629132a3ab04548e94825915a20928e9c09d05a203aa231c09f08c5474603180cf0f1a22ac3bb807f000a44d28e7c30501d5119e04f8466a39b01bc16980eaa397106c27151c583aa024c8e2487f90fe22cc8e4c8c10eb5471e26785e2a38b048418e914ea37346e423351c3807202a28dfc4b700c60e648df51c180c646fe20a83ec8f231e4406751bd915646ee41b84e4a373009c07547918f221dec03f47978f2e033a8dbc77b10751da60318768a36b1e3406751b3850e0bd289ad1350491226645988990e0d46c63bd87eaa35f0ddc17c514da29a09323fcc88f0ff146b61438308a3571e6c3d55143802e033c8a18764a353049c18851a790c61f628d2c1cf233d468e03681ef0ac6058a408c89b102146860939136903b1ff440e47c78f8e033a3c7c78f019d451606791450311467e25d9089819e13a4844878ca33b462c1bf5149843645228cdc77b0f0944a60379128a33332bc2278c70a32f460413387d1114946063889180a32b0d5c176837ea32701ac0269122a32320fc3fe878aa31f1f644318788a31b041c1548308a2d3026408382a922d1462e45088028ed71dac41f518984520c528c3c2d304a9461639f91838ea6227c45988b08fa322543e851178e22141c2cb85bf222d1dce3b98848a2530b4c89451818e321cfa8bfc8c110af22cc42b48a1914622823cac795019d45f609a8310a2f7214c43388c68e831c4438c87410a0e16fc44f8521108722cc421517984120e3a896c105225945de11d83148f7f040c3df513780da07b489b5175809e430a8b9c06b021e111404551718bd615fa8b7c2150c8e093a8b6c89b0f851dee44d877a8107040c041514f80ca033c8a7815a8f0722b43c1512fa25e0bd28b5c8bd0ebd41c63889111117b1d4c83888bc8eeb21a43ba88bd0ebd45a602a80b8a2cf22b43ea514da29a1f0a8b2c20907214576033915ca297072c0cd80cf014e1f1e3c688ab0f011efe04c804b01711dbe40e876b819e1dbc3cb47638f7e1f1c3b1876b0eee206c8a548178f22033a3b4c0cf0f1a1e443b187690eee205c8a5d14b00fd458e44d8816a2c31f1c431881aa2bf13542f1515d842a09228adc1b9041945661cc855107e5455e0279092a2ab06b41885153809a020a8a8c09f099603aa3cdc89b0f35453e3cd914d91361e423f6c76b0fd9452e00383eca25b02640dc912c8f3322ac3cc514985be01bc19282548f5b223c3d6513fa27e1efa8a3c8ab0f7d1ea645687a8902722ac40951458f52450e456878ea283035418447c5824e05823cec79d111e1f1289fc8ab0eed429604f90a4a27b1dac3e3513b918244e6459887ea26f0c9c0b051358f8e033c3b58794887b10f40445133842a091a898c2f3225f033c3f388ab0f1944b602980b8a25701bc16f912984360952044c06b0111449e03782df0436095a892c7190eba415c39e51238216020a890c4d90bc5416638c9058a23f0f1c88ec5d10a75446e2cf874aa233088c38751178a4221243a087738ee6229a88ac71b0e79444e44e8775117a444638c875e8ee322843b8880306f1443e37a82e706f1443639383e50aa9442e39883430e95442639883450e95441e09a8854a20b1d441bd5103a15200d2880c7ff0eea22f487d50ff843a015411d50fd8a1a167c87b50fb8e4a1d7a87cc50d0ba643de0a4853c8fe322fc3f850f58baa43ce361875690ab0d0c18847b58f6a211645188448f63215445f87b08f4b1dcc3d250f187020e0c37a87550e921802877c84121db22fc42a50eb82220c22874c2090c01439e3b887f5064543962aa90e39082213645f884ca1c30c1c17f80eaa1bf1b943ab50dd805e00c431050db82b2155a86cc2d90509435e392835f0641435638a85870a0a147a869c01d00620f5a868ce4705223f82867c05b07bd433610e8352a1970d3c1a990c9813a087416d8284a18f15cc2b58132a18b01ac0868082a18701ac22380888b030e9c2c050c1813e134c1d38466a17f194c38750bd8f7e22ac3f350bb903242e6447879ca16f01c426990b5880642ce329865d0e1d42c604e8352a15f03740718034a15b1c4c31790ab8ea621b445188b4a153087c38750a780e2134c20050a589aa119a851c4dd01d542860958516a13f1734257509d8e121c342be509b821642660358082810b042c035843d0109425e093814ca12b1734259509380d6111404350918d961d5a847c06b021a021a846c06b087e021a845c813211322ac41b4581813e134c22f457b8b021c2c2bd50878bea1d5a842c5e70ead420e2f48756a10315f42bd873320fd41f604f83a120f941fe2668071084a0e7c201507d8916132c22f507b8a26145483b830ea0f31d4c1bc88b11166200283bc239046200d283ac5d50ead41ce3a9885520e322fc457506f8d5a113c345506d8e221cfc314906b913e21ae459886aa0d3170435a9067853241963a987e3112a22da831c6cb20c317343ab505f8b82113c2dc505d89de13f4075505b8e221c6433686cd20b31cfc3ae9057913a415645f88bca0a71c4438e85910e8141460988194a09f1c4438f8740a09b143c2888034a097142c2d950498486099a39ec7110e79) (q (ReplayFast.packedGroup 6 0x4ab630b869e8fef0b041bb87950fee0d92955c0f308e6011405452a98b9e071a953d2a71fce10747ee52a78822105c7f052a58b9a065400e80baa547012c05d52a1825a1f5294fc6cb09614a76086908d80a2423294dc1e702c14a661cf8573208d4706162821523814a5e07a804508f602a28e2c78322ce471294ac04f088e021a949c6e70ead4a460869280a3bf110c04550438c3e477a81ad035097613148185035a08612e481a4f17806204ac20486630cce1c3a756c6210e1d399e733816d1e2d399e73381751d594a3e2e98756a51b0cbc945c3ab07521c3a944c81d07d5451604a82c722894a1e8b38274a50b1734254513fa27e0922941c4cd08054a06222808aa4ff141c2d9527da27e091a93dc4290805394625e8e50a4f312ec433527780da07b407552758efe20fc274527383de0582938c6bd0d49494635c9250a4df44dc936c01d213147fe03691fea4d7039410646f18de21d5a934c5d10ead499e1b580eaa4cb0b540f891f0a14707c485152638b3a143488f5261872a0faa92fc6d901d549762a28162a4b71b5444787c8a4b3049c0b4525782c600c42005255a35e0f6a929c3330e1d428e17190a2a4a31844352504789b21002822d04709924112927c1f10bc5493623d80a6a127043c849524b887e0222924c5d10a79491e14591c0a48b1d241a45243899a1002920c105041948fe3768756855f0abc3ab523d821206fc25080baa4770e7c1eb523980660f6291ac8670f2e1ddc40e9234a46f42a411d523580fe48ce00383eaa46315440ad522f8ac6059a916c39f08111e2607c82bd012a0a2c01c8788a4571dec03f522989b6489e1cf8402a44b013c84c521190ce4842911c39507d948860f687c4a43f20243a9521d83c6083290dc39f08520f6a90cc6bd0ead47ce855862ca3c718f41ed51cba1da16ca8e2c0a5000a09c28e1c39f07b14706052918f04e146d63a9880906f546be1d283a30e1d45be02a82af094e02f28acc1d710cd454e36180bca29b0b8c1b9514b809a426289ad0b702c51f6602981b90fb142de39b8338a16b45841f647c781221f1a858c067226922fe033914c917703c48a548b980e242d245bc4bf23c51d8e0348762916b0e9c85b48b381f6472a458c4bb09d122b616091ae91570b2c8e248a380d245ba44dc4c122b1225e04d90b0912b01c48f9489389724702448c091238501fe031807e8c571c4c315462d8e2618b20c4c0930311091e0338246815302440544271812a09c20c5c09303150636049818c87df01a41f743ed80d20fb2052c0910149114e04b845287d701a41f543f380d20fca1f8c06907e1092e033824a849f019c127424980ce0922126c0670499056e032815a88a3025c2284455812e1152053c091014d02ae04880aa8a471c5429145278e2a149a292c7150a49148638a852084eb025413a4457812e115a39fc7110e7d1d0e38887428a3f1c5428f4273812a09ca317c7130c5d189e38986268c531c4c314488b80da454a43cc8a310f1214645188508feb228c3fa47cf91461f3a3d1c8a30f4521b6451886c910722cc44b482f916620ba3efc8b30fbd1ece45987b28ecf226c3b347bd91361ef2433c8ab23691d864558760904722ac445480b9156208a404c80b10111f9640587e48fa7202c3e947b990161ee23d3c80b0f4d2176433885c90a7219c429484990ce2122419c8671065208643388208f6f219c3db487d912a220a43dc89510f520c644a883090df22544374707917e1c1a43ac8bf10f91ff645f88748d6f1ff435b488f8ffa224a432c7fd10c920fe3fe883e90c7218c4484861911e2182185c8ad06151d964568764901f22b440747bb915a1eea3a9c8bb0ea522be45c8752912f22c43a94889915e1d4a3f7c8b70ea51db645a87528e0f225c38346b791121ada185c7ef0615005e3b680168ecf1d9c00b47658eca005a3b0c761002d44ce0339132a3b313348ec518780de461a87ec5d321f9446e397911aa1b3027486c445f813e117a060c099018102f604c80bc84ab01bc12a4461813e1182232c09f08c90976037825c84b301bc12c425780de095a12dc06f04b50a1604e8284880701c4201416180da05820b3c06d02cd05a60368168811701ac04540bb813202ea05cc099017102fe04c80be82cb01b40b2416380da058a043c06b010d414604d9050832b026c0ca440580e21012203c071080d10060388400a14f0e9c853508f809e423a8abc10f22ad02160288084a42f07843e2c06d0f89477e30e80348fc722543f147d9820a026405d906301711f5603681e102c11e2613887d50fb222b443187e90f120bcc052837523bd448e03681e12245485612f82f4a4271b2c2545211906e139a78bc17b1e2d483e144822ca41b17cc3ab440980e21022905c1e50bc51fee35f82b48fef218c3fd47c38f86226c3fb482b8ffa20aa904c09101e60a4402180a4a40f00c41ee5205813607ac8f8520380de07841958160a403086c17091e780de479a8ffc1e101d547f610d823aa3f70fec2bf51f985ba1b8a3c9c06b009e021a067c793019d020e025806b010547de027909aa3eb013c86251f3886a021a8f8c11523df133c07547c78f8e02a2891d12302c147b6036816322470074891408d80a202328f5c5ed0afd47a62278aeaa3cf196c12b51e5812a453a8dec8130eed) (ReplayFast.packedGroup 6 0x8941a95359812a0af43ca53578436095a93dc39f24f54d5626183990c8e0fca9a9c64707e14d4604b84c110cd4d3e130934d842208b2998c7210eb9491e088918f83c603aa8c1c11103ca03aa87bc4db080d3c7e018932f209a0532774d06b0e7d3ad61ab837a9d2b144c2b883ab0e1d39be036934c9ccf173c2cd850d21ed396e303862c9ca3017492a4d7da67e03ac04d8352937b347c4c883b91379347e1dd83b51345344e236846b1bb5005e00b834892971c448278357230509ce4228880802f252c39781e3041a173c3ab85a30a8a0d4c04d81ad035e06443ea837301c203a415d82df05aa0b8c00b857f0af61c34289869308ce4cc4139918f1ca109ce0f185ef06e60b8c16f82bb041a065c1398cf79cb633dc6818dbd02de347a67bce5b1a2635f467b86851a1535f60b78d7c9a27344c3428d249cb7399c72d816d02f63c7c3428ee89cb73a540ba8e5b0d0a39ba74ace950d0a3ad2139c27326a200e401d91c59bc605d46e44273a38a35f40b78cd31a26010413951c5a48e34046688cf71a16341467a8007097203cc145864707e6471440a517fa2fe16d2349c6a70d7a117a00bc72f0b461f5410685cf0eae065c9a785f90ad61c3c32986310756100c18a8435085242a401a8621006e1a0c3498017231e4d469a8816d02f637ec1398ee8a6a34d440ba8dc904e6396a9a8cde304e63a528c7d18f1cba05d474b518f82da05ec7784017802e394668a8cf902de363200bd2471afa463c6748ce71ca233746698cdb19c6025c235839708a6019408d82151056005a8c7c27302de344a139c0f3051602948c78272a48f334467b8cf501e60854923534f841a47062e7923e9afb33ac6b88dc71afa36f4079804105161a148e0534d80e215ea9a5c113020a37829a4c46d014d4d1e2d88450a68b107c20d8f069ca312dc72846698cd209720c4c1d3024206229a1c2d506114d06404885ea67f027416d80eaa67b43042c0933b8d7a1a8299cc2df04a94cde36280bca66b02f436483dca667017401a5331a3ee0c52997c619265b1cd4387532b86021b2c05882b4a64f0af4109828904e14c9607480d904ae007c04353218abe4c5626c8406905b134c41653138d124c361ae92f384de0d3296dc2ad020e02f2967c3670699415e82b875ea59b175405b81c6a58b41543ad50cf84863e8a507c6050c5127d63fe886893cf172c3ab49d58b9614ea4e0c719222d26a6181839092cb04a40ca43df92ca0f7c962867f141d261e358931492cb27d42c292c5141e024c04b85a30b52279c4ea87230a0a1764960885910ba214446385570ebe053c0ac835d12ca1cc41a1833a9297078c47ac2db06e5234635c8756905b0e9c20143df93524b1450788d1011e20b44e0894b07be0d6c1ab88f5130e08241a386010bf60e44932838c94031b243ab49c1935220b441ac6c50ead0f7e4d4882d07be4c3409a9325140220d44e089d4906b14ec989885b0fc620d24e0c6b30e264c9c1dc93290b2a149a416c5cb25b627521efc3df138227549868539105a42444a54a0b90da22024e0c9a913ea024c04b9321258120b64d4930d07be20b44ea92db012e02443ab85952655246e9948526905b14e41e8932f14021acc41688358d66024404a891a905b1f7443a92ce87bf4c344e083df105a1724979482da61a27041ef90cf0a720ecc04b8091090e20b441a88750f724cc41e28a01259a282c996894b0d7e1d5a996c135012602449965331a61a016c99283d8a65b4cb4997c35b25e54cb60d492f2a19f14e497e43dfa61a26a44ea90cf25b64c421eac3d500420f7a995c495094e393a992d2c50cf2283a98fc10901794c364d4931f13aa024c04b932526194ca642488aea64f171487989c0a64b4c7c4ea932113e94b3e9678756a6434b1450793210b7e141c42c88450b2a147a96dc5bd25b617342e78859138227d447a8845076a4c8e283813d0a494c861dc9320a63f172c98f53218cf2280298fc9f50a7a140c286931313ce216439185d910a2163c2ab870b258a283c3a592c5141e05641a18964a58b4b1498ec89f23014c6e35592cca58b215c96d9139258a1d5a98cc84310d6189c380851ea62f171498ac3bb090d4c4e04980970a0614344fa89e70b7717642dd53118d821d5a987c23506294c3696089f4a6171cdc2c153098e6e0cea983c50d0a7d4c1627d8600a6071fbc43e868ca603143429e52ff913e1d0a97ec6a90ead4bee13e8352a5f3184434f52f784120e3297ac35d069d4bce0a488f4a5e32124977c8a70e794bb64228520901f203c41c52eb913e1cf2974c3b30c4d4b9e30a861300694b9643a8888a39f0bf48e752c18b7e4b02971d18b06f54b86103820101d54b7e11492dd82920c52962c6a925894b6e04980970b7a172c4fa92c113a94b6613e86a0a5af16f43ab52d5a3061cf2969c27d06994b4610e8284a59f1af43638a0b14024b3604b80952585246e14e822b12354b2e4508880a593228439e52c7899e140407552c5812e025436086b91402282c961c6070d194b0628385b8a57f019c40d9163227a205c0068248a57b026408280eaa5770e7c2138400a573118c23383a121294ade3c188149c6703ec07780f91c6546f61f691bd00fd4ad60f2811323dd42ee0328551113642ec0ad52b38f321e02958c19f01494abe160837706c9))) (q (ReplayFast.packedGroup 6 0xe74752841f1d4e3aa40368e650bda05c473f439d80e2048c75482198bce48fa091c123082e105410c439b81c6037c2f1421980da08647598eb11cda17dc742421980da086475785ed2909086603685eb0bde39ac0b88e828247048c0358d0900d60864209840f1a0a33fc1ce806b081601840138019272e525483e91e328ae0f5c6788d0319e611a424f8d27012e12fc66888bb19dd0866035840b1a0e4e5c2f285eb2925048e0358d0900d601bc67a806d19da33ec0718061292a33c40e681731a0e17ac682945f0972103407f874902460f942a7855304320e741cd8091012e3344a058d02873b01ac0378cf5059a0afc68586eb19f10e6e0e68795227a0e6a10cc06b1a0e33ec3a4806f19ea330c1088219042e33cc434889d0c7a18ac39e8a048737056412742178432085c383412380d601bc67a806d19da330c03088cf13da52641cd82cb063a205c8a791630026048c09283f30c921914a4b439b80d6330c82c431f902e458c1f98013073a0e6c8a7831f292d526632382cd102e458c1f98013073a0e6c8a7831f0636525e39e8707113952562f685ef1a0e104c68254939a0a517ca2b8756a923181c35586289177010c45d548f8e1a1c242bf548d8046006483a814ca9171bbc3ab54898c0a189aa43c5d1260152167348e80a90737340e68dc8a9033bdc0b88f54a8ff4004a3ec4111ff1478e013801923c551ee0b88f5aa8f301c40368ec302da39faa3bc7190eb551d616682bf1b721bac6c354738d9602dc259546d81c6009ca36547187321142693c0df004641d40ca4cd799ae33c4668819b19dd335ea388cd7033a349aa38c19f03323352a37c02700321b0c31c83d8a8db1b0c35c8460a8d7516c6c95469802a00148de53af8d664ebaa33c5052219519620d8f00a8c701ac6c8545f80e2517ca30c41508363a72a2fc07100d65176680840d19fd5106036806b288105460aa81512285516e20a841b1fe9516695b80a6a8af009c00c863907b55156282851e9f3f1cc41a194289f3b01bc036817502fa3aea7bacf7504ca3e727bbc06f00d635bc7bb82651f3d514e12f82611b1951468d882f4a89f0d7419f4f419dae35740b88f40a89b33cc0b78d0ea89734540b78cf89e9b01bc036806b1ae23b8c0b88f4ca89301bc036806b289234440bd8e58a89301bc035817502de33d2a23c06f00da01ac6a681751d9151166cc81731a2d510673d944119f601b4035944382d6345aa20c06d1cf601ac6a04e7b9cf605c40bb8e5e9cf739ec0b68ebea87f093c3ce815aa87b34840b58d04a87705b477d4e8582da05c4742543986be43eca1bc379286b20244644e6982e205dc734543385420c22a18c149062150be038806d00d650b677c8d9302e23d5a7bec26304c23df2a15c235061d50a6037806d0679509e223808aa84b1a1413a52af839e4abaa11c2bf21611d8e3b18248a8431c34113541f83ce159c0b1541d872a103c1f5541b842250661668248a82f138c915d22b10754fd602593f4887b014421e541588a20ef44088826a82742bc201541189b6100aa07c66126ad503606c80d70dc5502e24b94098742117aa03c2c301e6205a414c4530daa218c41454058b620632a01c1d30242056aa00c06503b61e529ffc38306994ff628993fb875e1c3a9fcc2c5049d4fde0ec815aa7eb040c04353f380d2191c04b8685042a4fcc92d8248a7e74fcc3edc2710fb6223c36a53f385de4e569ca86d4a7e34b8c3a153ef908a200a9f6c5a10bf239bc82e469789ae1a5c1d78460a7d71fbc43e8686a7d321f442d53e782c60cfa9f2c06f04ae00ac07553e3913e21ac31353e18b6a1ec63d881a6a7bf028c1ad93bea7bb1ad424253db8a1a4f6639b870ea79b1ac49e653d7809a02229eac50f07b14f4e1dc93d18c0e189a9e7c5cf0bf94f361db8626a797078c99f487f90fe1a1a9e4c7550386070402980bca78f20cc43853c58fde20c424453c38e6e15e29e0c14506294efe0d587b50a49481e00e9206a77b1acc1ab822b05da0a7a9ddc35f1d694ee602b80c0a00f04d418b4d9b9ffa366c2089006a76f359c7d284111f4d4ed6367864ca27f44fc03f53b3909a155a9d8c5c7027a4e1290cc5cd24314ebe115862ea75b04d429045a58b4a4dca6f9d3ad1bf211ac6f953ad88da11cc78253ab8b464dca9ccc71d27314ea62798600a74f053418853a59092147a9d1c5d5095d253e366875c928f027c04e86b10d5a251c928894ea6eb026404e86c926e94e862d3853aa6f7026404e830326f54e7e3aa82b4a73b026404d85d3029207129c7c09901364e3a9cdc135038947ee39991faa733162496a53978b96166c980539590c61e529c9c7530f7206a29c8c6070c514e3e2e7820903854e363b688a10e854e2e22785b2a713141c2905387a70e05d418e8e90a70f33f40ba8e9aa70b14142c58520a707171c39581590b1604f42ab90e30a414e06014801b02994dfe227868ca6fb1944387537b8d8a0ad29bcc7ef10de189a9bbc87d0d114dd611a82b6a5cb4b9434448bd917a1d72873d0e711851dce3b98520a6e71cbc3a552eda5da1db29b8d3290a3d4dbe38892d4a6db0674709536b85b2088412b5369a6ce086c337823aa6cf0b4c9ab536580ae02f29b1cb0315ea0edc573536189b222e29afc6af0d9e220c4609330a6bb0894387535b8e1e) (q (ReplayFast.packedGroup 6 0x1bca3a8d6a9a4f01ac0388db3032e01bc6b5840b00c206bc67287570122010407a94571b4a493437787811b0e0afc43348cd80de01c40358d6b00da347406f80d30bda08346db8387070617dc0ed8d871b3e36cc15f8101063a12ec8a788cd073a233a348c06b00e201b40b78d1c873701ac038806d1a3a15143488db50a920e6c6db46e7804e00642e58d268d2301ac038915d1b66048c0368d1d0236364c0ac816b02ae35142f985ed1b6e1d243ab86c5097601bc038806b1ad6454c34882bf059a361c3738db88d23517c037807100d635ac0708061004a033c40b87ad22da4b146bc82850d2a1a446d88db9280a1d64699834b1b3d517e070807100d6009404a80971af236c434a8284a2a7034c038806b003203d48a98ce4a58b0854162840b049e190c3608680a2bb048c035807100da3474818806b00e201b468e85ef0bee36dc2a48db4a06305ac6a24f5b80e201ac742cd431a8e10346a24e6d881a35ba681cce9081a338a3c4cd85081a362a091c78922ba39b4091807100da01ac0308d03258a40c47428da51a8a347468085f70eae076c6d987d90976339404880f508f61bbc6c382bf24213a16818806d00d63d6c68d8d4303b617dc3ab8e851b513d6e7ad85f7206239127adc395081a1314818806b00c23d6c7e88d4703b615443ab87d919d21bbc6c593f3103a0fcc32386e51b854fce04882bf01e61e5a9c4c1f31c8b175c72252c59cda048c2eb81f322ba1e248188e459c8a1d5a721c2bf1c8540c601180190be2172c2e7814d1eb53f46036806b1a363f3e2068d209367102c4d94f5b80d6517c6824e458eaa1bb42fe4e43858a35d2681c78922ba39b4038806f00d635ac6b4840d19de35ba3c4ce6d00e201bc7228e4308361e247478fbd1eb648fa3c4ce6d0f12340c7b4c5f10ead340e3c48e43083639146818e6c9eb7008c00c85350b9e0532681c06d00e23c340b8920d1ed122ee39985828f13390c20d8e4500e222ec7ad878904221bb46814f5b80e21bb475248bb9c86106c8ae80710dda51fa3c4ce430836391403886ef0dda3f9445d82630f1122ee038806d11763c3279bc29101511e2607080df01a601c400c80250dda1ae436186c50dca51b414280bd206240f47e887891c91390e722915d1cda01c479b8f5b0be61d5c038806f1f661bbc7ee826300e201bc7d980e101be034c00c80250dde1ae436186c50dca51b47ee8285017a408c80d8fcf1c8608543c4c6850f113cde038806d02e23c02722c40b1cda457420884151e6e391496287490b5a14d40369389247e3c129c4c07d1c8a1c1c09152c5882a10448ae8e6d00e201b4a3f8ef702e217dc7aa4e45882a10448ae8e6d1c8a3cde0368ea11cc617dc0b88e7c9c8b39b46778123082a10448ae806d1e0a076c0378fb51ff2131473685d700c2008c00c859b029a0c347c482610b9e17f43ab81ad03721bbc79b8e451c663f7c0498291057e44ba8aece6d08163d8e01380191ec60f5c29b83d90c7a0c5282cc5f71feb05c46e64f638b9a102c7544ea780e201b438687090b053a7674e8d93083a3fd274ec417081e3642736ce6d0816009c01180190b9a173c2e583d71d3a05347534eb18e3a1cf274ec02300320534038806b1d62340420e8e9c9d63105c2078cfe9d4f01c40358d071d4e10447514e6d824648fc2eb85f88e0f15444874631882a402a10cc41f2001048e20581230c621c1c10c84150822105c7588e6d205a179c8144eb18e0e08643188eb09ebf08548584eb1a47e105c208841508163aa48144219824618c4383807100da0864758841f02ea3c32758c071081640e420d8eb1203d126e162915c84331c1c09186310432102c038903f083a107c810903b093648fa383c6310246102c038806b0e0e3d7c6da8db308323ac46d24f5f80d6102c7af8dbf081a3ac46d54f5f80d6102c209840f1d6236a2784d11323013ac67368ea9a8de1d5a736c027003214e4693c5cd07ad1c1e091863104321c1a661c291225d1f1e12f94228e0f102c038806b1b8a36dc209840f1b8236b4383849b804e006424d853907ad1c1e03580711b6e3714209923f1b8118c667786308c930a2c3e346318c92048c205806b004e006466186311b8210343838dac8c63048c3248cc3081617b42f28631081a349c037806b004e00643838d689a4f1d5c25c806d00d6349c68d8d43039a39b2742c4b900d639b67368d77058a1b94a3686ef1b5e369c9f98d849cdb038401286c50d720a12693c53728ad342e6dd847319d118c6324806b1b2e18c42cd839a8c6301ac3a485e5081616b43ab85610ab2515c3878da90c621b0c4d9c9bd13660edc4e74cc380d619240388db70246009c0118cc30a56156428b4cc38c9201ac0388db70246102c6614d098b7e4e22661c06b00e2364c2f280e301be178c2cd85610eae0c346ab870f0c6201c403594571b4a01bc6b586ef1b0e1b0c12f89bd26c5192666186489a070c347c64cc38822106c6618cef8be248fa661c07100da40ec78685ed117705c47b446498c92048a383c53707b60f5c363948c8c93102c01380230032192429b83db07ae053436390748c9301c40368649082a408478085ed28f51926324902b1e0a17b40b88f5e8c9317ac2fb8f0902e23d8a2a7c6490c8e127e39e92c511390e7639b833e8247048c038806b1a02) (ReplayFast.packedGroup 6 0x4b04877d0ef0a3d53d628a815d261553ce98c889ea9e304043c654ef827a445a889d1130e791a3e30486cf0d1d53b627994eb8b5617e2a74c05d0965539e43e88c50eb95396971904ea9c722848c054e183be03aaa6fc3030de95376441931ca22b4b2c88a54db8c0e536638c906ca9af048c47054d58246265aa69c71329a1465e1219196a9a31aac3039302a7bf171c9ef53bf8b8e4efa9f0c5c327c1505e07d94169053130c414514583aa451286cc4d721b11dbe262876ea99f042c04554078122501aa66c10105f142ee0ed90ba9e2f136c78b48b781f622da9b6c6ab26d9532e0ef81b09d531afc7544f3780863cda467c067119d50160eb9404a7a71aac9e9534f807a4d3a9a9c4c726a5493607a924ca48f0b5492353838a0a4e0a952c5cf25494ac602092b08b77142c2dd54c981fe22c2456c0fd1159228e16488a2913701a444d53a18b964e82a32c05d28c94fce25b93f2a98f07ac0ca48cd80822332a39c5d528e553160f081629cb71aac72d541f825a507a334c2e10cd1530e1af90faa29b07c48a6529b825a4a6a937c10d24dd53060868894912303bc44852f98d764be2736c6551cd9251e35a8946a97f07ac828523d80a648f2a5ec69509320a9c7c1cf83017a52ee00f8021050a03a423054b98c8e1d8aa5bc7010b7152d63aa94ae9f07035c06c8285006611826c4c2dd01d535666c48d5904c63e0a6c4c25f04c23622a59c4d90abe4aeaa58c34b071d52be2d385f8a95b228439f54ab84124f3aa54c21b04a9529e2d4874aa7874f0c90b54a58b3a14eaa51c22b0d66283aa50c2d304b5527e11586b30f9b09a4507886b0f99527610d8258a937219c00783ea8d271a4c350549981f21d8a00bc383002d525e1c38f80a8d3042405f4763a8d21d8a9fcc21527f1401e2df9006a6db0eec72d50078b8e171453d4f23a00e4db479154958b9614f2a49c115022217faa46c7370e6a1012a42c3530542432aa3fc3bb07722b92a3dcc97077631e2890c56b224151e610882cb048d4a8e08192a2a8eb013484b5465854218f4a31c21d0475517e38791af28af186c01a449f8e32127aa0cc39f24854fce1cb846b08a14f8e32c9410a1b31a6c2334f7584424362348cf7504c61a4299bc10b284d456e0f0810522b5478e09691369fa31b1418441b1836206527c0c111041a0c247b1c5cf10693d6e04f806d066a446438783af00693b1e0f683729d5309f41594e6d8e121c3488c8e4585a6095a6ddc0570171203e20c847b01ea12e41ca880f283a458c41d84e2901f106423d804501ea162c1de880f09c5352e049812103a6450a3b7c09300d2151c0eb876f283934de08694269a67022c04480d91a07008420049b78d62189a373c71b0c0a4f8c39f439b8d6241b218dc6472831048e373831b0736048c03689b7082e340c698c1771d8d340e20589b7082e01b420a8f1908223c1ca379086936f01b4035840b1a46103c7548d1a8f1317540e346e799de0c6c1cd840b0f1251bc1cd831b0dce1e260368fd108221054782431b824605b47c0812300d605ac18d85f70bd617c46a5431b80d60e6c7b18f81024605ac7ad85ed0f1217cc3ab946d06351e266d6831f881a370218dc123073634cc7c08f631a6205ac7ad85f3026a26dc3a4840b0eae0c6c39983150c761a0218dc39b098a076c7b18e6d00d601843778789057e34dc681809101e64fcc40e86e507363d8c73681db0246046c2628d331f0205ac4db8545229e0c6c7ad85ed1d4e01ac3a4858500e201bc03091e30cda191c9aa8a0d198a0c7a69bc0d300324cda698c16b1eb617cc87949b78e92102c03585ad0b9639147ad85ed1a6e10346d6855121e6278420680e301a601ac0138019136e117c6d3846d0b62340c69881af017534de2f680e301be01ac01380231b8236a42a889e121e626dc22f8dbb0b6211cc69b8d03035e0652722c06b0bee17ac6a5ce451a9550ee33783daa68316fc283851e8f8f08443e346e788161b9c3ab52efa68216d23b8c7710e854b161c08372a3c7370c2068dae9cdb01bc0358e6d1ad1457604880971c3d454e28b870ea00f067c0cc8e089f03048c0b6812302de01ac1cd812302d635247b18dab081a35e46df4f6388163aa63738ea89a67048c0358d331ec605b40b78d989ec734cc1cd806d00d6345c20b8efc9a67048c09a944100d60e6c0368d331a2e10542fb943a9a67048c0b68d3300d6048c09a94410736518c20685f71b2d34ce09190070032102c0138f80873734cc091839b02da01c4036817b1e1d34ce2058f631a651ef614891530f0a1ef49a75153852202927c0d1e30c7a14cc87983d89a670e6c0918d331af205b47c05031863249127c0c07100da51947864d798dda421a699c123073634cc09a94789a67048c0bb839a90a71c742aa885325dd349e3c180a48d2309847c0439b80e201ac091806d1b2634741cd8691206123360cf88cc919f025410a8764919b03c4053469180d601c40368d1d02361a446da88cd0b9e08242fb85ed1b6636dc69388cf1a66522c6c34d3380d601c40368d1d03b612ec0378d6b01c2037c15f8101229e0c6418e83731b3d349e038806b0d2236d42fb806d1a3a17b46db81db1b6612ec08d88cd0412173c0378d6b01a6166c6938d33012635e4a458d87020222ac8a78d9f0632005a6bcc06b00e2)))) (q (q (ReplayFast.packedGroup 6 0xc4290fc357243e3ad2b2fc72b2cbd5a261a4830eac8b591472d565f82b2597a37cc6f926d9597eb2f85b4ad0f1be472d51cba39621a29d2cbed1806591c1dd8505274a4db2b42c34328615a0e1af8378ad030d748bf567f8a1617642da4861819e21842ee567dabd60ce28bfc7230a1617648bf875eacf7113ca90567986be547ab00c02f2c0146e604f91b8aceb08acb3a55618d5241d4ab056778bae45aa211c07d08464ebab15c3472c560c440da81ad0eae1bbc1c8567585da0a628c4c135231159ce0b68ef0ace321ac72d566f83c60d3aa73d4e72cdb181c344535ba6b657a2b35d0ab27a159a614e96678fca21cab32c3b92b4d598e08581c6a6ef1fbc3039376acc3090c326565f90a2155ab2ecc0d06ae2dd2b2dc4d727f6119ab2cd2c12caf4fa434356558a4a1be49e856538f46200aab2c44f09092086ab2876c884721c44108422aca308acb215599889e0eec9a094f7108e061c43e959906a5593e2e981490a860c5402e964da35e0f62b25c3bb2c0d5926aaf9560ac8f2cdc1158adaac8b43b443455278e26549ab21c3bb2682590637c862eac7f0eecadc563d85ba0a12b15c3472c5558ee2eb8f08ac734fbc29355a18d5e5682b1bc2ed0ea641e43f2963586ba4bcc14c56338a2641daac5d58b0ea558c626a8462ac5f144c387550d88965432b16c44b076612a2b15d0cb061d58a689c9627a0aa4c4ab0dc30f0686586ab12c5d92c4743b42da562198060d5c5b5535f96c232245fc953326bd587e7ba961d864a0d32b0dc8f501aa078c9e448f586a623d41a756198e4230f2b0bc28f090d50e61769438a393220c8e4561589aa1182b09c3b521a9584610e95feac1f1d8440683bea5e34bc49a0560d8382071408280bcac17141c82f4bdf97be0ed45f647c38c1e4cb21b2c7c306c9420690b9080ac130bb41bc56078a0a4dc2a7bc5bf29ed581604d802b2bd1580eab18367031e058c19b4205abd207040e2801f040a02f21a8c09b013a0d42b00c1912bd15476a8e84b0abff0b4414255fdabd60cfaafdc88921da417aafcc3a108c157de30a870ea62718243679313266150dea1b86ad0d5e2d72a1bcb850d6a31ea3aed4370eb957d62ec9476abe714342cf853aabe307c41a755e384de578aa90c50b2a41561639893e7869a0d3c7ba818f03224f9a9cdc0a1273540ee96783672b0921464288858a05706b40ca4dc1a05640ec2088dc0abdf2a943598a3eabdb1cd430d870eabd73dd41a655e58e1a1c2caf2559dab3a04a41a955e986a60d3c16d8284abcf1b0c93455e584a619b2af1c35d06a15786835873cabbf016c1ec54b589f652d2aeec7112719576e399870eabb31aac3578a3aab371aacacd55d786de0d32880d10106f5575644088790c99574e88895d1830e4bd2ae7c35f20f157361769078ab9732242e08c58a2771b3cab3913b2661572635686ab18ad0a36355828d2719571e2e08a76a9bf1b14a6f55c5a61616b2ae1c6cd05ce1bd2ae0c6ab1dd24f42abfc2e72afd445635591152acd56fe1db9546ab7b559c89d875aab771acc44155b9a7a24e969d28870ab6f173ca9a55b58a0a3282ad9c1b7056d56c62df85c518d154561ab9514ab5f0eec1dc8c2aab5b0eec9b8559f8996567aad5c86d100556a602e83da8eb71b3c390875aab4f141c9b855a587764c62146c6070e86227c43591390c520a3496155a3845641b2ad0c357115d567e27b84628173041405c559d86a654b40ca559b8d5e2ce2abec5cd2af9566613792c2ab2f1f1c6e85543aa8621c2a68c5c506ae5342acac5c50fdd53ae3aa94eaab271ff444e55918c0a1c6c836558f8d9a0f84325558d8e6a0cf2ac5c80923295626088926b06114dc638a9370ab0f0da46be55859eea0ce2ac1c4f70bf9560642587a7030955fe0f9837eaafb13dc2fc557b86ba0d32abcc1fb232955de24393c70c5955d62439573a78e4f42ab8c71b0e7d55be36686f4aadb015406054d187761ab438a88af0eda5344419886d090e0a3c9b653fb875a4feaab5c7ef10fa559aa75c4fb29d555a6339867f1891557e355955eaacf18243678686aacb21b49b6556386ce0d3aab0d5610d661ac45ad556196fe1ad4639555f8d5e1ab45ab555d8a061482aadd0650539556605188af2aaf20cc24355558c8219ec1eb55538246255aaa8c0550175553e54785c918b955361af837aaa971ab43558c74aa93042405d5547936e55168358742aa8721242935541a6324bfaa9fc4cb09ae1bd2a9ec0a1057154ee1dd95398d621b9aa9bc3a709a61182a9ac19506a554ce1af8bb2aa63061c2db552f8a0e141464d552d86e20d32a95c7190e4232f2a94c34d03d20652a93c6070d5654968558628a7d7181c35593eaa7874f0c2bd472d8e5a19b2a91c7330cd954862ec85b2aa3f1c8c2ec916aaa3b119c26584b2aa37039c1b95519910221b49e85517824626c24b4c12312d154561af94e49357048c4d55513821e021aa88c6cf195d543e2898034a33b467439e52c38d564b0aa86c1872581542e392835f0eb952de29286f9909221c237bd4b70dee1be43469509a7d216e2a5bc889260643b4a5b54e3a9c6230aa83c33b2a0b079c0968194a95b1c64a568880aa074ff42335501830e0d3a994d3290a4953fe3da81aaa9fb21f434753838bb24e0aa7dc03529f3145438754f78a0e) (q (ReplayFast.packedGroup 6 0x18042ac85610bbe5bdcb01935b179a4384392917906ba0da41a58b151afa08ac211807d01da5a94adc931909c204d409f87050a121fcc95483210646040c721823f02a1434610290f51e0e5b947ae8fe1204f08242e790258b424c127f0d6490e263f84acc8b5d17ea0d5c3b6886d2722406e1158afc9fc31c4cb568c6f1f071db442296989ebb081487a8f072dca5924b008b6919323174646844f1eba137c27d8c39076e55cc9ee4f5d98ba3264646844f2dca173c7c18209295618042af85df0b42468c23183d518720edc80d8f5d1e06409420a816b1b4e4f5c74f4f83991a113c303871318020d5c7c18c39076e1fbc981886f1062585c72d4f83991a113c38993eb0d9e19d464b4f07ac92173c0cb87570b4619fc37786e5247e0f5430085f90412177cb0d8463035a06bc7838f832b5e40bc7f08e471d4640a481384c30202010423680a709cf46442734f8398b62ffc61b8c8b16ce2c142e08357076e08ac8564f078b9e168c91f86010412586c0d681870cfe0f547c185a30b9e1d5c397923f0bf2177c2eb8601040e1bbc339867f27565924b00910b062a005c3ea95eb04520d349c8826f043a21a4438823b050a43b443a884900420aec98d966d2586100c261857f0a063c1cb6b85bf0b693c1e28f8fe120263edc8148f070b8a04040338f8b83b248427c1c5cf0b4648fc300820727560824b0d81ad03e659248858315002e08a41a6939104de21a4439887510124b0c7c1844f17d22d449dd8ba69f072fe45b093bb17653b4e65c85070b7e08242e794ab0c02175c2ac85610b424d6c628818721dd3b3eb439340975f175c2ff4477a1a23e2a102c5cf21ea592423b93a504120814b728baf195a31ec65c85050776176428f884121da16d40c395632c452ebeb7282090b9e580c5d7959907762dec65085050a3e211c437936d04562c525d7cc6f18ce2ebc2ec8556840b43d4b248477274a321464c8c5d040a061cb728c8d2daa1764227905f10b621f4961826f259e597c5dd420598ba2da464282090b9e432c1a795e906a60814ab181c306d6007c0198bbb24b23e0c98f83dd02b22c1c1158ecf1daa11ac76953a5a74a5b94a7596d50e2654ccacc95ad170954ce5ae8c6717ea0d5cb7a54ebad5a592a9d2c713190a2da460083572dca5b2c646535f8b564c1223bd62b08ee586c0c781872c92580433f81632b0a4d7c9d285bf2b5e4d0442090ed2cfe58945b853a598b61704b75535f982231b464f8b7919165b5c2e2960696d759c44004477ac36063c0c396492c02058cac284770cfe2dac9af85bf2b322fac5a9966518454d7e3898c5317ee2d7c6178bb10b82113c1ab95a1076e0d7c37b907910660a2c2434b6b8e2617642858b6b0b7e5664b6f4b6b8a1617645b585c1174e5ae45f44b6b8a1617642da885d118e2daca6196d916492dae285965f171511de389847718fa2dac601962118be1714ad088492d3111de30385cf0eae11dc282935f0b8a2d545d48bed2d720d7c2eb94eb184a5b5cb7785fd15ee137c211535f8a0a1c8c9af963f16a94d7e9d2835726e24d7c1dd8ba8a6bf1c4c9d2835706be4dc48b596f92dad11de30387130b9e31545b08bf9176654cc1ab81592db616ac27d93050ce63c64b77847726bd5b6e62a83d518620edcb6d8f06ab0b1cc4ac2836f06860c3c19e867326ad5be62eb94eaac37173c3ab90cb2c360d3ab7bc18f2be1588e2ab8bd6a75b588c44445578b7e141439581592cbe155c0c3884f0382210c9d656f58b7e5b2ab79d667053d5bc62e78756addf07cc1008eb511ea20040d6886b062a08a431656ed904a20e2b75cc8317721764b74c50b2cbd589628387132dd20ee4ad3851f06ae2104b128c08add32f94b748c3ea1df0ee487785b4add30d5cb65566586ae5992b73c0d90bc55b96b7285bf0b823172b72cc8d0b8a31bab71c3b918595b861dc93aeadbf16d442c884526820ee4b2f8b98adbb0edc9d756d787765b5ab6dcc7d1766315461883b702b21d2477b55ad9932307c63d83572b595b662da885d2b422e2cb2f8bf6ac973284b258c6eac0f0d5cb0356d787723092b6ac5070a163212b69c4f909da03aab68c5d30a795b2e2ec96caad9f0d5c17695ceabd744acaf555e3913e227489c90552586578c88853e98d0e4fa42db55fb8b8257eab66c7330e1e515e30c9456ad97142c457951f10ba5b261ae95010b69513eaf68034829f213482a850b0bb2155c3af814f289d5b1e114906cad8b16fc28393ad06295b0e2ec95d2ad831c7cb5a56bf8a1a4c042a0859d2d7b01741ec96bb806608eab5cc72302b2530c8bdd17b0aad5ade28395d3913e227442b90552ba616d2b47c6ab04565a3ab5ac6070d56568a889c71922255516aa28628a7674ecc44e543986ae50e2b59c6ab2d1d5ac62ce9300abfb058c605917f06ba57f2b57c05d246d5ab6609835716f545568aa90caad574b2c96156a98fbe2002b01d6012c055a9e28986192bb55a961dd954326d95a8e289932eacfb1acc3558b84ac074b3c1b383411eea59f439b9602ad434644271569f90161e02b4ed59916615a6e1149688ad330eec41091890a4d5a5e3b98742aa335464b36506ba0d61d0ab4ac101058644ba410c71310415a4e35986ab16cd5a461378298ad1f1cf4835d06b27215a36435884327224624290568b8692) (ReplayFast.packedGroup 6 0x40be06880db061140b68168759205d4936074924cad1b0b4416b86a0ad0f0144044567f86ba475ab38c1e702c55996194834ea28303948a0565f82e23bf2926c0d906113fae022924c9d33366474c816d1df93f0e1c1834e8fe732843f98cac9b7b3f0c6de82631fd559461d08034aaab0e84a9f845e9cd7007c01995549a6334c47418d0702e239aab27c303057134c6b258d311a45592e0b5816d1a913a8e0bb8ea284e31a141385645875a117ab1fc33d067207b40b156338d5a44eab15d3d92c4b561cb19560986ae5822ab0c75f21f65582b11cd991fae098c7d6562181aa5b9ab0dc4f7263d585e28b812b0621581e16f8256ac0b0b8c371560389b2100ab00c41b04d944d689a83369fcb362c7ef84111fc956d6b6a95b51919118ea9f8462a827048c6a989029dff1b04b784e9b9dfe3a6a9f3c6b5053d3df61cf94129aa74f9c6a98f7d1ee157f61768266abd70cf4af1c12f0e1d56e60a08034a0af1c643a1835d20ad56be0738402aa8f15a42ae870ea7cf4f9caa355ad8246240aad1c2e104ad566637f851e97272e543678b92a7cf099412f8d66a7534f9c9d455878e6e53e2ac2c5d3209a00d40a1853ca8ef175ca3b5573846a0ae29d1c0b7274555863908bd49dff3bfc0b68da2aa8f3e647be8d80aa67016c8d783d6a9c704ac387529f8baa4a7aa3bd4e328ed54c61af9124a4cf0da493354f38d7e5bc28aad155061d53aea79859529d553ce5fb858f17b54ea69d48c00a7cf165c9f353dd8b2e4f72a75c58b17b952d600c802700d601c41ee8448a7d71c64ae052d58b2e4b529f3c59117ed4f762c88c7ca4b349642ca858b18814e969d2909ea753162c60553a5a572116485253198b2e16645a153038b2e166461b52f18b2e16445af52d58b22320a247c48f0ead49ce1dc966aa4b332142c78c38a1df4b441a650db96d2162c5b94f019e0a346c20a8f0090a31cac285844f0b82176427088510b6543462bf92730af1406e5ca815918113f862e783c709e6447c2a1850f0b9e18042fc81b9214a12aa7aec123125d3b3e8c9844899ef591482f4b0581ae03541b949d7873e1012343c4f10a0235f211fc6070d0d05460a88e6702920c54865818f047e0824af38ece847f05440a483152196063c0c382291cce173c87a964913ae08fc76781f319ee52542a1870b00ba4f9c8fe835d160933de0a88149062a399c865818f21ea275c76781f3047e59242e785a71eba052418883152196061c1148e670e164f9c1ae8325160b1d0caa2889d1152181c4048b0506f63ad43a88b7922fe2dc2582cc09029e30424ebc15121ea59242e7875702920c54865818f030e08a4b028e67047e5a1476781f3040e06bc8fb8b05292a150c385850f076601749f3964f08ca47f411d834b296a0094851862f10e620249f3835d2c02058c0cb89d71d6a0df467b8b84960b05440a4823f21ea592418a85cf0b4e2c147aed6bd0a812c167338149062a432c0c790f51d9e5a140c382292c021c2c9f3835d03e61c4c4eb8f5d170a32e45828c7a9d9f173c0e380551d9d3d7630381f30c5221cc4048eb506f62dcc5bd875122fd3b3e2e781c7263e02f4b7385fc829f1c8c0a74b058b82487a4ebcbf518261704afe423fa1ea0524188823f292a1c2cb27867f06911fce2278c668a130524b45423f8b520d220a8cecf0a1205442e7960325fa43d411f87f313ae2cac5d69651159d275e28385bf209e227cae993190bae56bc27d94aa8fe731b45e583bb0b8a53cc827423fac061c6487a8b6713ae2ee46458b050fe608fc82795a329561c0480d44e18bb21382284c6070d563b3c0a8960321ea3d7428490db2b3216fc2838fe08a1343d428495990b7e141c8689115158d434687a871f2d1e241c11f94ab0e7a406e2eb95d28a13142487a86070e3e5a3c8688af69ebb43d4b018f5d16c224dc5928b51047e1704227904f203652aa7aed6031eba43bc56491158e325a3a877d0f50e3e5a3c4858af5047e170422794ab0e7a406e2eb889f2bc6215ca984f5dac062ecc580871f2d1d3b4e2df85c517513b3e0a88ed31d9e3d727c1c5bf0b8a31b2767d0f52ac23b3c5ad871907764bc45bc4ecf9f061c4c1ab87191d9e0d5c63685c527193e0e5f9871907764bc46084f5d8e265a4c5ff8b6706ae43d43f9938c9da7054480d86ab21ea3b4c7c190ef0b7e141c38c8f5d0e7943be30390db96aa43461dd95469f071aac38983571f0616fc9c64f8386ae3e0c38c968f15ed3e0e35587130b8a3e0a769d0f521a23b4c38c968f15b54346b4e8b369da7566438c8ed2a037054430390f52036434486d8b510e32113c88a873d16ca227c43593cd0cea2d0a86dd0f521b6170438c968f15e9436e1ab86ab0e264e32868cb610e325a3c580501b96661c64b478ad69fc32c8c8278f5dad1a227a783d6b515ed3b4eb5a8ad49d9f16fc96a4e438e3e57023f9cc5b0b82322a284c7192d1e2b2a270c50b21b50c861dd96e2840b16849d44151840a43d4b248f071eba05445c28a131972141c190823f1da50c86b7295ac82a33d7410290f51e0e43440a8959916ba30b41dc901b1d9d05467ae90f5040a3c1cb728fe113f6054411fc50109e208242e787570de24f248bc818f2b0d054610290f51e0e43446238f5d2dae31bc4fc89fd13f62decb728fe104125924b0285cf2956))) (q (ReplayFast.packedGroup 6 0x11ac6ef522b81f648acbfc4e6b8066088c73583dcb00f19b434058058972104c274580380ba0f72c00d7fd09c95ffe23597f90d0a5ff641c882508a55fee18c88a2aff311acbaa57f7a6d64d9c15b401380260faabfacf451db605c46b357f386a607a41a657f18d6a220abf7c69906a55fb6bf68a850b2a29aabf6c58f0b1629a2bf5c6b5053906860d093bcac331c8cb0c57e98d622d02bf3c35706b228c2bf2c10d0115124e2499786afc7171c2e48c58abf71ab4afd57e18a1a576abefc7e305355f7628285890a410f4636383d0adfb22bc3db81a49e47141c09e85209ceb3c8c73a56578b4e4c121e8c5d107a25bf2a52c3cd294941d62d394948b67113c35696570b653d4e36590749deb3d4c0b88ef4afb7142c2da57d9a6ea40ba6a7cd4f2fb233641448cdeafb30a2c1478d50afaf14dc1ed57d5a2c60fb28f0c81d2f3135d644d91e12809353e66e8d4f052235d2be9c6ad0b92220aaf0c71d2bc24ac2a58d4b10569494604e809f24a15f4613e8ea92f9f0adc08380baaf9b0c3c18880592f7d5f2e1dd92b0a78f042c3c9424b8422098412544898d6212249e3862eaf9308242fd57c784fa4b3a406c8131019516607a972908da5162be2c21d2e7159ae355966aaf871c7c971451d808e14721b2c2cb063a0d9412655098e6a0cfa9f4d3e9089e41bc3809508a7d31ab422785c127d15f0635f86170d415efe13e8283047559863949660af7b08aca4857bb8abe429abdcc3ad08cd5ede19c833d03da57ac9ed8162af6b08a41875239803e48e2bd9c05301815ec62e883d10a755ebeac38034ae031374b8057ad876a17143589540abe307acaf857ab80c601940348d1ca2f71c8c8bd875eadcf173c0ca404b80965b9a8e5c5bf0a0e181c1dd89b7089e472abd4d3970b96166cbd3c05b0a754396a2a850521c94e2e285938aa98b185ca6257a58f821eec11657a38ba61502a52c50d29494a1627b9284af431b5c956579f9956162c64b579d8e160ce2a5cc4c729715e6e077807eaf33073c07f8796af2f133420357958bf2044c2fd57938e2a171c441579183de178a790cf21033a06647054f219c06067c7904e838042021a73acde31cea066c7414e719ce2066c73e578f9bb637446ee84c704220e54207970c935f1a144d7578d861a0e42b2fc2631dc55116a22817d2cbd5e2ebc5817d02e23bc2bc5d78d1a295c8ebc5817d2e455e360b98d8caf1735740b98d0eaf133bc468a84171dd95e1e26a940899db05cc67657858442479a8d8d1b105e55e0e32a870e884b1094a0c5781873212fc1f655f9899657e2bbfc6c50d862d3c0518c2caeeb0074bba577d8062007435e86bb07b15dee8e9834caef300c40ca572783de059ab71d7272dc633e2bbbc4bd098e3922bbac03107b15dce25e82912d295dc60b58dd6a263025415e82892261477e08791deaedf088416c8254ace304b4b38576d89a60e9c204576ba3fa5da61a0976780b20c42bb2d2bf07da5d8e007801521615d8673693670c815d7e20984e2ac2b0e84b0a57258d765c92baec6c505655d6e0938164aeb30b8412d575783da059ab8bc5972e2d514607c945100fd5d5625b84e4aea720241be57518bae5d3e2e584fb295d5d362e3813d0a4d5a5e28285892d2d5d2eac08526ae93135422f554d86b2553286dd2f121b554fea9f86d90d3d5d1e1ae823d06715d1643d88c4ae871b34a6f57418a2a15fab9fc34106215cf61a0830eae770c0c1c7538d8e2217241ac938cae7301747e653778e264ddab9bc06d069e04b401a5499857e5262873c72521ce43eab9accbf0d6231eab99c10109c95cc60d981948f23018c3c8572f8cc249eab96c4b90a9650728f7c10f00d607c48f7572b813a0b640755729897e0e641f554c7825a531a918c1db246114761ca840f0a3a0ef2b93c17702e23972b92c6110d41207e421881eae4705c476b572181f201fab8fc811077d5c7630b92d8824b1a6c230411b824a046c290571b8c0a0e6a855d0ab136d5c66037806d0e120cf2b8bc5c726dd5c564fa864e8ee714143b9873cae271aac4359139141e4f44114826f05655c46387852b06295c3e39a9428acdb0d74969565186820cda96cc6bf25b153b62e694eca99b0b0ca6654c58d72594294fc0b7253d08fe355823ea7a31aacb3652b18d564f4279bc0f31e6d03c607892b0a70f049ca624f1f80663c7a3dec0ef0f791fde0b69386895b073c3fb44ab895a1d5425551618c8e4d548b0824cae1b191c85a831aab771c4cadd43018e26220a17dc30105f603aab85c5c10ed95c2602d90d302995c1e435862eac271714b09570580b60f5ab81c2290c5d4b8e971873eae030b5c8c156ffa59e0d9c150838eadfb026404f84b0adf70574b7cc57f2c0615f2b7bc15d06795bd626085b128e15bbe194870eadd71c2c09956e7820602f2a21d44317da17145fc55a78b7e569ab71c17702d63452b6fc20925515b6e2838524adb3175c2fd56d78c2a39aab6ac03503220d3ab65c513076158be39b962ead73503437a56a5869e078c47a569d8db65a3437a54438b7e17045f44e7b9cf63504a218cfaad330f142878540aca31b5c35054f98e6653e2735c6c11cd540b681690129f9b027cb284f7b832205040e24e179c2e3f3471a828f1f09385e70b8289052238a270bce1705163deab47d3411341) (q (ReplayFast.packedGroup 6 0x4a046f3978523da50746a5881b1b9244f489183193105622621a94ceb107620c108824704be621e3758dd4b10b0b8c9f184db005a03aac41d1f71b9d62061708de701d203943ac987f8bc63792c0dcde7097a040432182bb01d215141fd981b1b9201940ec943f1ba20b643328dd326b2218c36a8685267a377aa1fc1d900ca0c7490a8817229e45b4008824ea42b002c006943ea17b040415d82df05b637446e9878924de373c24d90bd2429606e1fe981aa847025410a87c72846373c131879319a161f615d82d305aa37446ec8215063a500e127879d280561ee0438cd0b0f30ac41448265156561de0e681cf30eb37241988dd885eb0af414482f4b0e705c46685871821a61be668986d82223fd2c35c17130d305846e458678a8a1544c2052a183b6075c0e88dc91b964a846e658658ae63792c31c4350115618621a8661264a100ac2fc01b013e03446ef8087088a378421a90891bb96176035810d01d5616e20a84171bc217ac6f15859839e0b0443342c7812a0b1c40b51d5857e0b146ea91d51ba5615e9a59855897212dc25e8ddd1bbe379c32c976cb0a70984c28cdd706563742999d1af2665613e0ec8dd706563722844d84b2111565e0e481cd039637246e58563025a058a844c0ff00d212dc04b95971baa5e14844883b102e07440e681cb1bca37246e5812d300a468c6f15597ab2e379494e8d131bb6043407f84b71a6e42646f1801d2ebe20ec8b197292e5a15146e4984d83de058aacbd29d1a2603fc25b84e31076458cb9485471a6e378a844c4b701fe01a404b97852b2e37940e89088ab2f458cb9485452b2e07340e58dc92ce2372aacbd78500d2025c25b80ff10ce20dcacb80ff300a378aacbc4b7012e111c8ba8dcf2b2e61346ee5597a642190c3309596b09b12dc41b843d1bb6344c20684e2af0b0aec15e82bf0586374c6e897851bcd612e2068ddb00a2102c044583584be084415f84b900d2040406c84dd09ae37946ef8097306a37340e88867106e612c206908d1bb5612e25c84e3211a344ac1ac097097201a404298351036458c89e8817048e076c0eb83191b924a846e55847810a37540808265007a01fc3bf883f308d61266ea826502020b0c9b582f50512374ac23c4b5305d6116085934b19a20214132803d3061610e1c08dd6b08305a46e451ef84360c528f5c4c523de37926a5d8371ba20afc0858069266e42346f18ddb072a47dc84d808b1b9e00dc222821104be378425c81012e5a352c40a881b1b961eec89e8247063a37648f5983f8696374ac1bd2811bce0b8432d8257003e426a940c6cd25023724c1f98371ba960fe94e8ddb098e47b499b8de3283a206c89e810b23ea022c84c8dcf003e60fc169867504ad60fe6e882cd0c8e08441278dd7063a0e1c6ec82d53073078c7c05837821642346ed91ed098e4cdc0458de308161114a0e98371bc14a06085983925023782c1ccde702160784c1c8dd52136006cc1d80e91f0260f61c38dd6b07701ac8e691d31ba242d46e958399bce131c8f6810b211a376c1ca808507d660de8b1883b305d60d6b9491ed8a8a60d46e481e123d960d62a585511bc660ce2f68de4b06303ec03f582f820213a2042c415082610346688de3010a376a90ac2892429208e0808823106e131c20a84e8a64f0cac6eb43638d0a0af404a93270512459c3f4878f06c60bda3edc2c90fb560b6168830930570a8418a582989aa5ee2c13c3251bad3d7e04a8f5eb04b0d2c6e5526f84be098c6e78cd122af1e248ab8de08f130b3432384c702026084668917523ee378c6e69805082620ec41e916310c60fb41f886d507260e6493785470d06377c6f284d50f121182c11c647098e458c8b683ed002a0c6ac10c101059a098cafcc4152971122e24595f8a3df12fc25c8ddf1bc2027c8f7581f8d061b52c0ec2bf00ce42c43ca912f041e085443182871ba61b541a586832bd1531e36a84690d061182943d1e31bad44fe001800d227d1e260f981cd039637246e58789298d429623490a51bb207540ec8dcb1b92081ca6350a589aa030c06496050d061a6c2728dd3250e20e2446c4b9214a22344119163106e0fb4b99839508d25e1c6ed50a58586040425c86d50d0642941f69777a2c620ec27450a587264292b86c8a31bad49be00782c3020212e40349088a12707b40b381610ac600746f18413082e37848498cd0a3c35fbcb0248a38392228c6e687d5025a059c6e581d51bb20e0c467cb05002d228e0e5929b1b9501d62638647042a025416680672e1a0fb413188151036458c6ea913d11460c6403a91e1102d01d607b80751b9a233c08c87d4a3c34a6c6e581c9039607540b38dcd1bb2044400b50b5afca102c94e8ddb086a11146ee97770c8e0e5485a929d1bb6043404a82cd00ce191c45184c7072a0c648918dcd1bae49bc6ec808b081611141f691e11bc1606e200857330331d646f2520f8c8e0e5426383f2a3d7084c90751aba3d6160a0c4d403235606229bec65726f9605e21493e2a053605c6d584152051605e20684111b7d60561878311302701640a658118aca156c38745718ad615c488c4f599eb2603e6a081751d7d39560ba817b02fa39526f7d80f051e0a246f7580f9bd60a2c766580d82be602e39b857ca90352046c858099a263a82755d8091d5611cc6f0580988f6) (ReplayFast.packedGroup 6 0x12d4bdc519f83a2467abdcc40b086a10a46688ddb1a260e5c01f88b3282e20e413088251b9e114c10e97998d0a374abc7c42f24855796af295eca8070b342a8864728055c9e32d9356ae43374432d936a9eb712f41678816858f098cb9041699bba102c16386430c8e374422393671bc6373c0b494c8858f37741ca84b908160fb48b1883b2991017e6ed8ddd072a12e4034809f08163a0c0e484d50dd6379cbfd8dcd00be01ac086985d239a474c16a8dd11ba6376432381cf2faa0b1a02fc09f09aa1bac6f397fb1b9a37746ed840b09be072466884492e4e190c3238dd126ce0b4c8e68e6d00be4daca508257005e00ccc3897b91eb63722b93c395097201a41f68171103a375c6e485632f1e5c9cb388dd1064e372c1668dd901265e62bfdc4df1a9617b422457559d06137c6ef8eab2ea9530626d81c905ae617400d94c0a66f3a0c0338447087a376c99b840d1bca24148cf559785c6509e0e492c4a17342e46e886f324de375285cc395098e103c32183ed22c601a42c290b91baa03e41328dcf238a45241958dd92ede228c1638dd2a17305f46e681c905a6525a009c01303ba07446ec8dcd30860b540e48f808027105474184c700d20b2404a80cf10ce1e5c85c8777103a509cacb86471ba24d9ca508dcf063200f403f98051b9215440099230ab2f025416484c7284e01a47418795227a1e5c40e841503921da4c4483f11b921514c028dd12ff6059aa13c0691d061e5489e8797103a10540e48643112662241f880151b9215140b38319049e6142138c2c904e14cde6a58dcd2112377c26a809f03924cdc6ea810d239a1bac6e886471bcd4cde321942722ea373c12f8dd10116022406b9336a84f352c6e69597284e5e143218d4b1b9a42246ef84b91d0601a4035988b225e374cc498de70c8e4dac6e858938d365032c45c4d5013e12e47418069039203acc458dd10c8e379c85182dd1bb2374c1bb9130b1170724b9582e11ba6379c04a82892d2944be04a8289225d621e087808aa84f45d46e751efa27a4fe20e4d1ef19a2072420598a6a3df0724c528de1284e3774073841b1bb649ec32c988b1bcd0726c528de1039212ec6f281ef03ca37246e69873314a37840e484b71bbe12ec6f294271bba47bc6f184332f7547bec528de1039212ec6f281ef1b920794681c1731b991e362348580839362946f08e830f1a624c6e6988719a2340c6ec81ed1b9262a4c528de11d06509c6ee91ef1ba2072406a81731bc610cc3c997e51b9e1f1c6ea4d03b14a3784741878d310e3344c5498931b9a47bc6e8806703920b2c6818dc903de467c6f24d03a3de3744c528de11d060b2ca138ddd287e151468198af82e6378ac54d8a51bc23a0ca138ddd23de37440738097012603146ef8dcb074e079c0f481eb1b9237646f2943f0a8a152420084331bc5621ec498dcd310e024c6e581e73131621e8f78dd13116379cc5482bf310d62a6c458de7314a3784741878d23de37440e491d104c6621ac4ec5671b91624ec528de11d061e348f78dd10392352c0ef81e319a2372c6ec809305964744131988b1baa62463758de69d0703ec07f98928f1b190ca138ddd0f1a334421a94271bba039c06a8e8308051e3632194271bba62946f091ef1ba2019c0e480e7313a6244201882d073e377c04b8d130f1962768f78dd105966272c48d8a9312162b693d8ddab153509c2188ddca84f62946f091ef1ba2019c0e494271b9207b40f381ef03c237646e58de51b9a0b2c04980ff3152334420a919eb15362a4c5358ab881a4982c54d8a51bc2509c6e481e71b96024c0e491ef1ba2019c0f08dcd01fe07b46ec82cb03de3794205919ea84f62ac6e6817119a262a46f180d5284d62aec528de1097247bc6e88d4b03be07940f18cd11b9637946ec80fb0aa222aac54d8a51bc212e48f78dd10a9605cc6e68d4b03be078c6688dcb1bb203ec45558a5b14a334422298a781aa022ac4ed89d1bb16296c4598a38dd2379ac50c0f9313f1bcc6ea589d83c607b4c4c8dccb12b03f407c98939b9a352c66851efb1264c9c8f75893b12662546e4589bb04e3762c4bc66104ad624ec498de731163342c49d89301aa007c84c989719a262660b88dc8b12f08846e681df03c60d52681c0e701aa10cc6818086b12b352c6e680d502e6022c2238de2b12703948f358919bc647140be81e11b99622ec4581711b9207b46ec81ef3031623e2e58540b11b131c26484bd098637746f28de11bbe10b4bdd588b9b9a078c6ec81e5303162262a883f0a3df03948f78254b1071bcc6f05877aede02546e9585386320952bdcc6932f7160de26d8408af1f12e4169841530a660dc01e978eb0a71ddc40983ed0c864dac12d8331069960de20a80fb097201a416998312ce2372c04998050c86196c1f68de722c660dc1988dd9059e075440b583784aa00bc0b2580585a64d9c12d98531b9d5e3e6e78dd7065644a2a0ec11123fd10fe25b839708a5084e6a58dcd01fe0f842058447087e378c6ed978f300a05a6024839501fe12e4034883b107e458cb96941d07da37242a285470c8637949b581ef1ba6025410982c90ece1e5c08c987702d14cde00f8256a50360646f351ed8eb2379a891c7591bb1352ec448ddd2502379cc4392811bce4cdc6f18d4b09721ba46f04d4b821642346ed98371ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c04980c523ce1e3c44a8ddd063642d403d8cd0912b033427f8dd5025a0b546ec80e900621024863981890cb033427f8dd505a2374c1698dd1042a03a4062803122ce09d4341868508ce377a27fc4ff1ba2375c097802f0656219412c44ff819a035c00e84ff04c649bc66888951bb913fec4a80cf019a03a40968dcb0126031401884ff1bca13248498cd10f8e37748ab8643086a100a8abcd4b1b9a019cc4a87950fda3d7c6e982db115a37623e3d8950c8e1f1c8ab8dcea127033c033812d1b96024c062881722c61e5489e81c921263774323831b117e005418c83f30a8a059a849c0cf025a372c04980c5019a03a409780311146102c45c48a3a3a21e44321803f315913fe01884ff097a131c6f08ddd0ae65e3a27fc067312a033c066812d1b96024c09780c500621e543f6913d09fe37644518cd11a9622b46e648a3819e019c0968dcb0126031440b80cd01d200c40e488a31bba191cc1188bf082e0c649178de2914715cc20484010c861fa620591d089ff03a416d8dd3042a0c6c27f8ddc819f033407480d7025a372c09780c50062008c01480c303ae072c0ea8de51b9a37648518d4b248e0b7c6f38cd11baa374413184ff1bba52e420b8de30ac65e42066c12d1b9604bc01888a3019e377406681d71bca13fe2b990b30811033601480230392228c07584ff1b9a4d2c3f48de7283a375425e97b901da47546ec80cd1ba204b46e580932eca607227fc0cf1bba1fa46f380290046072445180eb0062424c26484bd1bca37842b984ff24855d960678ddd2eca377c451812d1b96024c06280310c865db420190c7081649ec21784351bca376c6f0857119a1424e0968dcb0396024c06280290046072445180eb01da03346e880670f2e20fc0678ddd2eca377c01890930c865db420190c7081610bc6f294c91bc1424e0668dd100ce04b46e58093018a00a401181c9114603ac076879510c65d946ef87e91bce00c4c0f8466819f1fa46f397b90052008c0e488a301d603b48ea8dd9019a3744033812d1b96024c06281190c8e131cbea8dcd0396033c84992bf21621eb46f2801507e617640c657d581da352c9a59783810a52e466857658fd2379c26180290046072445180eb01da03346e88067025a372c04980c502325d946ee97d5218e5e0c6f257d58fd2379c26180290046072445180eb01da03346e8812d1b96031408c97d530fd5d963f48de7019a374432397648fd304b409797fb0fd25fbc38747e99146072409691d51bb25fecbfe8ddf2f7200a401180eb01da372c062811906660dcc1ba90e11baa0be43f487a9280a37942ba924eaffb1a6c1a957fb914647546ec812f26fa5812bb2d7b90052008c0e488a301d603b48ea8dd9019a37440968dcb018a046425f97d51bca424c0e58dcd1a964d2c042876319a1424e04988bf2eca0c6484957d580ce024cbc157b98052008c0e488a301d647546ec80cd1ba204bc01897b91bba22e421a8cd104c65f52bdcc0290046072445180eb23aa37640668dd12f72379c93797d59baa375c193838116095ee60668dd1114604bc9be97b91ba61b8c37586e90d3637546f08ddf04c633446a590891b995ee6096826f06a5228e096929111460d4abc1c1d7019e1eb4a0252919d06378494898a119a14a467418de11a96373407e92911ba9228e8ea8dd92f06375c19388a2af0712d40668dd100ce04b46e58093018a00740678795102e1eb489e886322c65d546f397b909a6132c6ee8de10c8e5e0c00a831b24de3754c0f802f30560a12bc1c4b501b20fb44499782af7304b46e58093018a12d40668dd100ce033c3d697551bce205c8b180d9023200746ef94051bca13642678ddd1bc2191c1cc91bf07da5e0e668840b010d5d5608c84dd09ae115c6f252f5804600a40e480ed1d0603ac2688de0a3cf04b426484c7098637946ee8ddf218e5db28eac12d25e9033699380cc8cd71994335870e90cb07240b387ab8e665e0a2eec02f04ad03360178254818b031415d802f019a095222bd4051bbd033606280cd1bce0b3cc4d4455882a612c66840cd818a0aec01791e6818b0aec0118029005e07246e882bf058a37546e980c5019a473c14240cd9ba20b146e982cb1bb20d2c01880290046007406282cd1bce00bc34c80cd1bca493c28a94fb0aea04ca066cdd1058a374c1668de70d36377c34182cb1bb20d2c6e582bf1baa072401482bb018a61746688023248e37348ea8de1019a032408c85b1280a1ebc415886508ae11542ee83991a2615146ee92bb018f05f46f140c59ba20b346f384d71bbe136c6ee839909ba379401191d51bc20b146e982bf1baa0b2c6ec80cd018e031408c834b1b9616c4a0287ab0f5e20ac22b93f30d06376ca428dcf04221d9c01e929d19a147561668de7039213448ea533d83ba228c1938dd8a36f46dcc17528783b6075c0ee8dc91b964a1c6ec478d8392058a2b8c06309763a0c433883711661e34baa42c982c63722111d7b90ae2379411198111bc6379c1108dd30066007c16484032e5e102c6ed933d0ed712f426f8ddf1d565d5434283972ff90b266f38dd30592025474180d909a60fdc6ef86a70d0a61ec2edc4bd00c6107c62284e90bb61daabdcc03308125db4c1b8405096a377c6f397b91ba208846e98685086a10a46688ddb1a260e5cbfe88b2af73) (q (ReplayFast.packedGroup 6 0x190c2568de50aa213143cb881d31120fcc2058015072a42c46ed82632d0e3342256c0290266375425680230392625433480eb00f6061c33347c7a2ea3342099c1331bce01ec6e480230052072416b92f5216a19a60998de700f637240e98093010e377403280c5096a135c26e84d10f2e377c6f28de1103a19a222bc1331bce01ec6e481d30126021c6ee8065018a3754c4a87c70f2e207422b84d709ba13446ef8de51bc219a61cc855108aa0faa22bc18706a601ec6e481c9030e5bac0998de71baa12b433480cd1ba20c746ec87cb1bca00a401180eb312a074c062809300ca1f1c3c787a90232503434d84568f9700a40118031003a00bc8f094fb249d1f1e6ea84ad0266379c0c380871bba008c01481c9096a12fc0758ddf2ffa5032334cdd5095a021c6ee807b1b92008c01481c90cd237643e384b5097247ac2a980ea8f8f37543348dd9312a04cc6f3807b1b92074c04980871bba031408c914f0a8a15446f284dd249d19a625698950266379c0668dd100f637240e98093010e377403280c5004600a40e486690f1e22ac3d485450aa23794baa866bac4203aa334c0871bba01ec6e480230052072425a84b901d617766f0810f0aa74d2c84944adb12a04cc6f380cd1ba201ec0c396eb1b92021c6ee81c901d20b8c6ec831d095a131425c8de51bc2178c28a9170826703346e8807b1b92074c04980871bba031432384c7026617746ea98950f8e154c668831d218e37622eec133010e37740668dd10c8e01ec6e482d105aa374c6ec821530fa0c74a01854b0aa637946f1831b9d0617ac6f04133810e37740668dd10c8e01ec6e48119004600a40e4813301da3a0c0758de1099e132c6f28d751bbd04ce0438ddd098e03346e8864700f637240e9809300ca03143ca8797227a20742a981331baa49bc18d801502b20fca099c07b1b9203346e885531bae0c746ec8133284d154e0438ddd098e01ec6e481d3018a024c0328797103a1e5489e80cd1ba2191c45f824f24de00541088dd507da373c205807d211e3342099c0871bba131c0668dd10c8e01ec0c38dc903a6024c03280c50232331c18c81330a06092c3ca8797229e22fc89e881d0aa649bc12780150422085c1f687cb00fa09b2125c0871bba01ec6e48119004600a40e480ed1d0603ac6f084cf0996379485d8dde819b00bc12580cd312a39146ea40cd830e092c334802f0bba0b7c1698dd91baa033425645dd84961772334c0871bba01ec0118029039212d426384c51bce379417080eb0ccf04cc28a9620849700bc12582df304e0952125d2910c86376432a865b0496021c6ee8de7098e01ec0c396eb1b92074c0498065018a046400e8023005200bc0e48797229e20742a285510a9637946f198810cce37548f891871a6e3784996833b19a241343a491bf0b5a377c21d805e8ccf190c6ec865b1bce195412580871bba131c256c0871bba01ec6e4809303a60464062914f0a96378c2a88de500ca12b4331c5ed1b99092e0438ddd1bce131c03d8dc903a6024c03280c5023200c401781c9063222546ea989504aa5dbc3c7879701d21ea440e869308ce377c1cc940507e6476c6f24087849601ec6e4815500f637241258d031ba2375c18e8dd90cd6334433480870c860c6406281c9218e198c9628dd48cc7021c8ab86630cce136c06298950cd2190c3358cd104c63d7c6e9807b1b92092c18e8dd9006200740118029005e0d2ca7d8dcb0802024c3f45157818a625433480870c8619ac66882631ebe374c03d8dc904960c746ec8de7303a024cc1250c785aa0b6c6ea8dd3312a098c7af4d038cc2021a335c435003a0222334c07b1b9200743348cd1218e0222334c4b5010e092c18c807b1b9200c400e8023005200bc0e491c502e262346e68de70cd2199c3318dd1063a376417180eb29f6615a2a4c4bd0cb2379a1fccdd9267e374a12ec07b1b92008c01481c924ca04546ec91cd063a3742043c031010e100c03d8dc904ba431c668425d8062021c8ab8402810f092c18c807b1b9200c400e802f01d2036412e8dd1063a37646eb91d1080a021c00b9092849701ec6e48065018a0464018866b096a136426984cd1bca377c6f081db012e3a0c3cb914f107e15142a48de30496101420584272ff2376a125c66b09b2379403d8dc9096a076c2668de11d06046406284d31bbe025c8a785491bc615140328795227a036400e864307f2021c66881711bae373433087491ba216b49fc824d049617cc2888dd304c6373c2a094651ba919ae00e91d50cd63784681951319a1340e3358de100f6372482c807b238919ae01891d5080201ec6e4866b1bca157c6f18d03245e3342681cd4b1a0519ae741803123aa100c32184010a2a151403d8dc9018a04640ed84bb229e48543358dd0a2af01ec8ab5281a50201fabb2c263058e4a060028246a45f01ec8f3c55f2389475603d91d19b92431c668915788624712863cd4b086662bc6e6479d8f3a4fe285ac0eb30ba61ba849cff519a12256169802f30a5219626c84db250113fe26c84d31bca16c46ef40cfa29e033618c825880f7033403d8de705ba04b4171835480f7033c066812d1b96024c09780c509fe3754169886500f622548598ddc912b374403384c70f1e3a0cc41407b90ca1f0406684ff1baa0b4c6e88067025a372c1688dd3042a) (ReplayFast.packedGroup 6 0x376c00f840d072a095c32183ec8427352c6e694cd115a0dd46ec8dd7064a4912066cddd01b237440668dcf198e379cc108cd10426022a066c2bf00d23a0c25a80d900ee07243c48de709ae13746ef8de5012e0e6422a80cd0f2a219c40b913d0eee458c1f598670a8e0c646f19281252a3342066c077039207440ed8dcd1b92352c0668cd12e52206c40e913d0efe15249404cc7857e0b9c26b8ddf09ba379422a80971d0612d4c1a8cd1007a611c3c888bb83a23732455cde709ba37940348e83096a086c1108dcf1ba60af489787cba542076c0ee98748f571eac26d87c78446625a3d5c7ab03924f92204c7c709b21f2c20488958ae647123f4ce8305be0b641708dd91ba6379c0ec80951eb51f2e3e38de3083e3a0c0198393073e0e9c6ed8ddf096e4dacad18dd32ffe379a3e3c43126411eaea50879f822237343cecdd70cd70cacc4c4669807a03b40be807f1b9a09940888dd48cc70afc03b81c90ef645b4bb291c50a930c640b044adb12a13a222bc263057e62540318643227e152443343e79bc60b0cc4a84170636374493794b88637527419591c484bb10bc416928307561bb434f424f882e10746ee907f1bb5092e30886408483551c0b1415b85c2196c9f240cf873e605a066c07703924972062d83d1b99021e35f82b880f707449a84077806201ec6e480871bba01dc25a84c5097e12e46f28ddf1bc2117c2f78dcd09e6621cc39407780f6372401180290392092c6f2815b019a379c26e80eb0bba01dc1208dcc80ef093c0ad80cd1bce12b41258de508ae01dc0678dd1010e377403d8dc900ca031401180291a965c040428cd11baa48d412e881b103a44f43bf81552ec909760438ddd019e37440428029004603346f3824b1bca5c046ea824f1a963344a4c864300f63724062806500ee056c22b84ad246a072426e80eb00625ca41f58ddf002a429422f424f819a379c0678dd1049637940118029048237346a5970119a2098c6ea424180f6372400e81710cd23342066c07b1b9200741208dd5019a37340b890c519a10336127815b0496379401180cd1b9609046ea92051bc201dc03d8dc9019e374422b80c5010e3774323943f1bb200a46a59183070a021466884d5249a4d4c1308ddf1036373c43182a12f321b52127c15b0496379401180cd1b9609046ea92051bc2021c6ee80cf1ba2191c22b807700f637240628133039a37346a597828483021c6ee80cf1ba2191c1258de502b6115c03b807b1b920314011802924de04cc0e68dcd1a964ad466898211bc1056e03b80cf1ba2021c6ee807b1b9203140ad82411bce191ca1f8dd905aa0b6c6ea8dd324de42f424d8de10f9220749aa920f1bbe41f46ed415b81d201dc0678dd1049637940438ddd00f6372408c80c31d0662546f08dd504ba0b5c168815b1bce374c3cf864723dd090603b80cf1ba201ec6e480c502320b8c16e8dd91ba6076418e91e480ef092c6f280871bba01ec6e4854b1bc60c6c0438ddd00f637242a58de30496379403b81cd0cc501de03d8dc902b209046ec80871bba01ec6e4854b1bc615140678dd10496379403280c5004600a43358de7095a17ac2f690a30f1e093c6f086eb07ce045c03b93368483021c6ee807b1b92152c6f18545019e374403280c5063a19ac6f384ad102e1e3c3bd916d049e0f941f3807728f24a043e38dce80ef033c6e8807b1b92019408c801d04821d9403b90c319a1093e03d8dc9018a019440b916d22c6033c6e880871bba22fc127801504220fb46e7807d0f8d19ae3ce80cf1ba2092c6f280cd1b96021c6ee807b1b92019406280230c8e19ac40b88bf22c645b4937824f1baa0054108920507da373c6f0841523ea3342335c24b1bca008c01481c9012e377c26a866a8f3b092c6f281c901d2178a067c0cf0f3a0b7c6ec80cd1b9604c43d59880819f092c6f2879d05b2374c04a80c505a63754c4a807b1b920b7c6ec81d901d2046401781c923b6033a3cec0cd1b9604c4017825504ae19549964457804600a40e480ed1d0603ac2678de0849700bc22b8dd10f3a0b7cc2984571ba21e7416f807b1b92076c0438ddd0aa203346e580c50232092c8a78095307d092e017824a8f3b115c6e8802f1bb21e743e598951baa0b4c125c24b0c86095a3e5cdd9010e377408c807b1b921e740ed8551018a453c25691ec8f3b115c6e8831900f6021c2eb80cd1b9604c4017825904aa22ecc40445780f6372422b831d0fd2376222bc4571baa021c6ee87cb1bce191c3ce807b1b92076c2a880c50232092c90a914e8fd3115c6ea80871bba1f2c6f386470f3a072418c92c51bad1e760438ddd00f6372408c82d105aa374c6ec831d0f3a48c23e5c4571baa01ec6e481db010e37742a880cd1b96031408c81c905ae4bd4256914f0f960c746e68dd9070a04440c8820c895b00c425647cb88ae375416b92f500f637240ed80871bba15440628119229e5dc418c831d2b2e376222bc07b1b92007422b8cd11a963734334c1732186378a333c64724de04ca22bd89500f637240ed80871bba1544062803104c604cc3238de708ae12b604a80971ba643646ef445780f6372406281db1bae021c6ee85510232453c0b891c506320c746e68dd907064912099d2bf2ec60fca066c0871bba01ec6e48065018a024c0e980cd1ba204cc6ea8457312a))) (q (ReplayFast.packedGroup 6 0x88c01b8007007e00f44498ddb1b9e206c31e821b0fda46cc11d415b8972017c6688415312a49d2062c0751bba004c173805f19a207249ab8dcf007a0994111877d0fda612412b88ab27c901d633087c70cc2072426d93e48027017c6688dd50026627c6f080751ba20b4c33087aa80eb627c6f08dd5002601c40e484b500ea12f425b8de71bbe0b5c04f80ea80eb3754c488dd5018a01d46e982c5313e3784741805f19a2018c2ed8095102e45b49fc8319096a004c03880770392056c6ef809f01d60b543c4cdd90cd70c74c34415b9baa031403a8dd3058a627c6f08e8300be3344031815b0bb712d403a8dd3042a375c6ea801300e203140e480cb069a0b541c080eb0dd60c2404f8de7050e377c34287da896b01d46e982c500be33446eb989f1bc23a0c6ea8013018a018c25a84d909a6136c6f28ddf1bce056c99e81db1b91056e3428095272901d602f8cd100ea375c1308dcf313e37847418dd5002601c403181c923a60b44a3284d909a6136c1c383811bb637946ef8de71b9a376420d8097059a469203ad89f1bc23a0c6ea801300e203140e48dd702b6474c03a84b509b2134c26d8dcf1bca377c6f38211012e506c166913d0cd642c20adcdd7313e37847418dd5002601c4062805f19a2018c0e48dd3012a0b1424d913d0bb6056c07584b509b21e546f2866ba67a50046e4415b9ba6027c48e815b1bbd176e16a834c82b7194c32c86a71bce1a144904075b13e37846ea801300e2017c66881c923a651942698ddb1bbe00fc20d922a80271bcc2ed8ddd018a017c66881c91bc23a0c20a84b90026377c8df9163107601d46e9809d239a374437584e51bce344c166866b28ca09846e7407580ea056a138c3192e1a37220adc26f0026377c6ee805f19a2378420a85db039209c46e88e6d05a64f940ad91cd0d4e19d44d78de684e309bc062805f19a246fc40a9167042a1bac6f3834d04e20b548d6449386320c74c20407584de375c1c0834c8027176c0e4809f239a37446f08ddd018a017c66886eb1bce0b3433582611b9e375c009830321c20e04012801900da376411d8dc9063a19bc1a0896280271bac6f38de10dde1d5c02f8cd1059a19ac1308dcf05a2374c0098de51bae10542498ddb072a01d42f291c485a30b44a1945db9bba031402f8cd1096a176c37586f31bce37843c48ddf09aa3794009982d1ba51e2602f8cd1082a3a0cbbb91be8cd7017c6688e832bf1176e18180c50dd6379c02f8cd10de6378492680770392176c6e88dd7070e3734335986a8bb7017c66882cd1bae0e1c1c08dcd1bb2073c45b8ddf09aa606222ad367225219bcbb54223882a60c2062d883018a1bac6f382231ba2191c6ee864308aa20b46ef84c3012e01c4166805f19a2018c03b81c91d06176c16891d31fa20c2426c82a11bca373c3ab8261042200f43c48de31032205c8b682471f020c64431d86b1b9920660e885f31b991e2620f876ba4ea60c22edce83018a1bac6f382231ba2191c6ee864308aa20b46ef84c3012e0b3402f8cd11ba6085434285471bb60e7c93d84052c0603a49268de51fa20a1c35182710bb6469c6f194013139151e261841b072e5ffa22ac40b044637443758de7059a0724038842f086210a46f08ddb0a8e474c22a8dd31bca02542b84455839201c48e98dd300be33443218455112a5db222ac76b1bc103161118dd10c861bac17f8de70c8e377406284548a8f13642698de51bbe025c2b844558392115426c8546818b017c66884311bc605f406245718852376c205805f19a24a1c2b845479bca610c891445580e203ac01684028447190c0e482d327ca1bbc11197f72499088e9b3973d2941084e88c825682d30b0c40b405f82d2379c02f8ddd086a4f8c010808880bf05a46f3805f1baa5e148b98de11d06352c6e687891b92073403284b902e6378c223968722ea376c6e7840d0426205c8b184550a92374412f9336842702544828dd304be5c820b4c05f1baa352c6e687891b9205a4c578ddd22e637842a38dd124de084a0b4d1731bc212f4366805f1baa5e1474187891b9210d40b48dd10446025404b80931ba6377c6e590a7105a1514321943f06963762111d1731bc23a0c25e87891b92019402f8dd52f0a352c6e681cd086a484423482230b02377a111d1731bc25a1c6894169886a45cc6f0866130c24c9411183ab080e58bc12c405f9a963734c2f816900be379a0b4d1731bc2352c6e681c92982218c6ee90891bbd017ebf2929d1bb645cc6f08d4b1b9a10d46ee81692112379402f8dde8f131e248b98de08f13352c6e681c90f123754086985f1032218c6638de71bca1354c1d48199a9637346ef908910323772663c5d70f1237546a58dcd30be137c3c681c910c6379c6638d038ace17fa663c7891baa4a746ed810d1a9637340b4808a90c7135c16b985c8f1b01dc3c648198f12375408698628f131e246ee8435011634cc04480d90ade008445c47898f12376c3fcc05124951e261ca840d0972375c6a58dcd00ee07240b18161226e151418c8dd907d620643fc92ae8a9312e420692228a8f111c6a58dcd2112377c25c8d37011610f404484551baa035c06c8ddb003e008440d91630586103412b886310765ccc32194c6842737741098dd10f120c52109c44704261fac8b184558972022c21e808901ae) (q (ReplayFast.packedGroup 6 0x72445f83190cd509466ec81dd039e1352126c07505e9033603a8ddd019a01d46ee8643085e09346ec80751bba429c0658013312a00dc6e882bf0a8a50fc6e4856f074e133445c424d80ea37741d384cd019601c402f8cd1002600dc6e88263312a072499f8dd3085e5e3c41686430bb6126ca118ddb228e00fc3bb82c7083a378c2b397bb1b92076c6f240cd885e20b2065c05f19a203348e280751bba01c40e4988d1bce032c6f284bb098237846ef842d22a21b7c41640cbb11a379c03a8ddd2966157c6ed80cb1bc210b40adc65921ed032e02f8cd1007e032c03a8ddd002600dc6e88263096e106cc188ddf0eee115cbb640cd80ea377403b81c902c615cc6f284bb0992628c6f0407580ee072403a80cb019901d603b81c9049a0c64c34815b00be334400980371ba2098c15f80751bc206c4c4a876303b612d20aac31900ee07240aa9868849b056c03a8de100be33440099895006e374415f826303621ba46f387630822376c12687c9111e09048b08ddf303e122a120c077039215140ab82c882b701dc0e480cd819a49740ad41b18c8e628a0adc1b1098a056c6f241b180ea378400980371ba20afcc4a86673145056e02f8cd130b601d46f08013006e374415f805f19a2098cc4a94b93145033603a8de13146017c6688013006e37446e480751bc20afc13198952972131c33384170aa2378c2f58de480eb0f8400980371ba20afc02f8cd104c662540e49821019a105425c8de700ea374c04e82dd01d601b46e4815b1196031603188170f2248d48b6800502b2091a03ac0371ba2017c668801304c60afc25c9895082a1d8c32198211bce0f840668077042a01d46ec82e3018a056c6e492770136372c0eb8de52346581433186830fae09d20adc0770392074c0e68dcb1b9a1b940d88756818b00dc6e88215012a12e402f8cd1082a004c15f8263312a018c03b81c9102e48d48b68545048e05641644075806e374410a80950972017c668841500260afc131989500c601dc0e48075102e48d48b685450926091a03ac4b900be334420a8013006e374415f826300ee07240ec8dc900ea091c3e491470eee0b1c00381630a8a4a2203ac1d904e100de009805f19a201d415d82e105b20b7c6f38dd31bb203146f084bd02b6377420a8823006e190c36a87590d0a37944468dde806f017c6688013312a01d417082d91ba603146f0815b1bba10541628dcf05ce00dc6eb831b0e921a0436086f482b700dc0628de100ea0b646e982e11bce03a4009989500be3344b9786611bb620b42a38dde806f01d41708de7002603146f082d91ba6025416f8dd90576625402f8cd108160b146e78241006e0d8c6ee4037881612f4c4a805f19a200dc321949d04a2017c668803f1bb610ec1f38310806f056c01b424180be3344009989500ea0aec16c8dd308160b146e7821b018a378404a80db00de01dc1b18ddd04821da432f933286c7017c66886610ae210246f242419bb6017c66880131bae625403a82e11bce0b646e9840b058a373c0628de1097a018c1f0839508920904a4e879d065637346e487e922c60fac2a898328483017c668806300ee07243218655112609048b187e91b91031603a82d91ba60b846f38013312a017c66880c508160b146e783631bae10bc22084391bba378c6ed90b907cd0d8e15d82d91ba60b7c6ec805f19a201dc1b1877d0fce22b46eb8dcd0bee480c8e2477d812a625402f8cd100c6219cc2c81dd09ab37342f78de486c70b846f384c705eb10bc6ee42c5807a099403f877d0fda0bd2062c07505b2374c1708de7002603146ee866123b24a0c41683ab1bbe1a9c34282c52c5e5272162cdd305ce017c6688dcf0562099426a40c5858a031483e8dde818b01d416c8dd305c2379c16280c5098e0b7c6ec8013312a017c66880630f2a0d8c6e747958c7a527442a86808ed301bc02f8cd100ee09946e78dd7043652741969332858b017c6688ddb0822031403a82d91ba6004c17382c5293a61e46e742c580be33446ed8411007e031403a82e11bce131c16c8dd3012a0b7c6ec82bb00261e746e682c504ca373c6eb85f707cd0b16c4a805f19a20946c278790818b01d41708de7098e0b646e9809505be376415d80db00de004cc4a805f19a2190c32f865504a20b146ef85db1bb600fc1ca8411018a46f22edd4c509150b166f38dd3012a0b9c02f8cd108961a141cc86a7018a2bc42088ddb058a373c15884d585122afa162c0772665031632184c7312a017c668806300ee07241328dcf1bae4ccc6ed841121720fb46f191630482205c0ec8dc880eb01bc009989500be334403181c900ea37848a88ddf012e0b146ee80c5097e0e6413286e91b9e375c6f39357229252a419582c30c8637646e481d9102e458c1f6889b096b616c6f242c580ea378403781c9099a03ac0168661085e4a0a062c0751bc201bc0e4844b018a3794267972b01d6374c3748de70d0a1ba437686a31241031603a8de100be334406284171bc6017c6688077039217dc6e6879d30d5031625f809700ea3784009989500be33443748de705861f2c3b487910c8600f49ab8dce80eb004c02f8cd1039201d46ee84b9018a190c32d8de70586056c01b82651b9e375c411914929520cac36a8dd91b921a0c3ac81d91bca22dc6ef84d5237100dec4a805f19a2) (ReplayFast.packedGroup 6 0x5c46e6934b049a376c8e280ed00c6205ca0082411bca52cc6ee84152466088a062c011002600546e4805f19a205c46e6934b00ea1ddc1268ddb00ba03140058dd7070647148188246818b017c668824d1bb6004c06980d100ee083c002803504460e7c6ee40758016017c66880151b92004400980ed00c6451c042886702aa074c8998074810b02540498075b04a374a008c0151b92004c02f8cd104c60632005c0151b92004c02f8cd1031a002c02f8cd10022099413180c51b9e086c6e84011802603b402f8cd100c600546e48dd903b201d440b916d0f36219c3bb800b01b202146ed80c71ba20c7445f97650196033432180790022088c9fb8ddd0a8a48b2063c00b002a37246ec81d900be3344031801301da01d44338777010a376c06b8077039261ac6e694a9018e373a03ac00b1bb200546e4801301ae034c03b8095012e00346e98ddf00ea373c10e97391bb603140428777228e032ca548dd081970c7412340c58026035c02f8cd104c609546e840858026017c6688077039209349a5886280eb002c00a8dc91bb2017c668826500ea374418e88fe80eb61dc005c0151b923764009805f19a201d46e880c50266376c0658077012a374c11080971bbe004c06997391b9e002c18c80151b92036402f8cd109be02146ea8117238a031c3bb879927ee151495d8ddd246260ca063c01301b2031a099c0151b92004c02f8cd102660636c368dd48267031404b8ddf012a374c00a8dc90026017c66880cb031a204c110801301ae4dacc4b8132831b017c668841b0026036441b936b0caa1cd4387973308d25912062c0151b92076400980ed01ae017c668806310ce205c3bb9163019a02140628dd51bb609341328dcf281e4d5c099cddd0c861522066c0151b92177400940cba6963fd2062c0151b92076402f8cd100c6004c07688670eee036406980d100ee137c0428dd5022e375c19680c51b9e031ec22972f1bb9031610d9332810b004c02f879f19a101d618c80151b9237640ec801301da036402f8cd1238a05c46e6934b022237541318075010a376c95d8ddd082a0314001800d24fa0b1a042c03f049a106c3c88777001a451c1234075802a08f41ce4015802603b402f8cd100c601dc0e4878d0a8a005408a81111bc2373403a8813010a61ac0be879d1bae378c6e883270ace37646ee81cf05961054a4d40858026005408a8de10f1a12e425d98651bb901d641b8013002a04446e6805f19a2031c00980150222373408a8de10f1a017c66885670ac637746f28415299100563c680151bba159c6f1805f19a2021420f80751bc102163c680151bba15cc6f2856700be33446ea80cd1ba2004c0768663107601d44588de080eb1e3400a8ddd0ace378c02f8cd10026044c0be8dcc802b37540668dd1057e017c66882630f1a151404287771026451c03a80cb0362092400a83ee81971e342a280850eee204c03a8dd5019a374415f805f19a2004c131914700ee378408b84b907d6005412383190fa901d604287771baa03346e882bf0f1a151402f8cd1082a105c6f08de30362158c03a8de4810b01dc0e4816100be33446ea80cd1ba2098c3c68545002603b406980d100ee0c6439b80851bca15b42b18de3082e19a403f8dcf007e42a49998dda810b0afc02f8cd104c6004c26280cb03a237349a5808504465d9400392890f91032e00980ed00be334403181330362378420a80ca819b01dc0e4932702c1032e91a8003044501d62628813002603b402f8cd100c60fc41f98415001e4d2c45d88668027063402f8cd1002637240ed81cd1bca37342f691c48027004c3c64037873e1002009c18d00ea377402f8cd1002637240ed91e71bc9004e0668de1019601d46ee80371ba2004c02f8cd10ace378c20f8663107612b20c6c0cd1bc2032c03a8ddd00e2004c01b8dd1057e017c6688263312a01dc0e482151ba606346ed803f083609343c88777012e00348a38ddf048e134c18c933f0f11063610a8dd3013a03346f080cb00ea37740388013006e374415f805f19a2098cc4a806303920e7c0c68817012e377c269933f01d6376416e824f0c86606c89f840b214d093e03a8ddd012e377c269927a831b08546e9809d019a378403a8ddd00e2004c0e4824f031a100c99f80eb0802376416e981a831b45b402f8cd100c6004cc4a80cb006e374415f80751bba134c6ef80970f1e1ea413184d91bca4d443f382f906ea03a410a8dd3039209446ec837306320d2c1238dcb002213fc0c6425180ea21946ee4215819a378406580751bba004c01b8dd1057e017c6688263312a018c04a82151ebe4d6440b8643234e1dec1268ddb073e093c41694111bbe50946f3424f80be334400980371ba2098c0668de10ef609346ed80751bba102c2138662849b00fc20d9830819b1ba412680751bba03343219797049e1bb41288de503a2421c6e642518ae617bca4140cd819a377c6f380751bba13340e48071049e094499f8dd30d0a00dc6e880cb00260afc02f8cd104c6496c24d424f819a377c04b80751bba13340658071002600dc6e882bf00be334413198950392093c7af827107f1093e00980371ba20afcc4a80cd1bbe025c02f8cd1019601d46ee84cd04c6228c12686432f2e093c6f1856720b23722138c0cb002600dc6e882bf00be3344131989500ee)))) (q (q (ReplayFast.packedGroup 6 0x5cca7a3c6b92a7d054631181509e87169c7f044bf897e51c279fc46b087d3c7e25c98aa9e070a8c87f4ef58d864a12773c3032eb93b7601c979a9daf1b14b2746df83721b7a3b1c1ad0ec53b2e35c97a09d331434bd44e83805a3c7a2abc58b0aad397e39b93fc9c8b1c549cc428d8e220a326f7d1112ac137b635594e69bcf12f4b4a48218d6220826f2c6b12aed1fde03987f689c31c8c2704de38d62590a6f0c16f2c95377e35c969c9147228c92c42058b9a08126eec6ab2a31376e1cf83a90a8137668539419095d362634f86a509b636226ebc05922053756260846b27e65bb44594cc381e6330a6e9c1eb025206d40ca4dd185ba1a6c9684da98e160cf213ac2752052105c209840f1b5109d613a8dd1083a10646d94dd1a03a107c6d2427584ea407a6e7d46b200120ae2cf882a8e571b14947464f8e560f9430282430c9d1836302860d2c1d373621893e29b9704f4ba54dc9a94656ac8ca4da7a97e15fa113c253044d363e2e5882a9aeb1c549764d4b8b52058c093812f292934ee9d9873c9a67173c8744d138b8a56921b1c71506c533ee38894dc99a3173cbe4494f929e542a663c6052cc113462688076912b22544ea4abf845633624d7c5c7027a5a5a4b1c5cd2b05253ea1a954c9267164cbd6427584ea40e2490c86b108618a43a69384923b3bd46c7404384be084414880432f49246e89a8160920b1aac3598b3c917718249da48b786b6028c2e49065053d22c63898715186522b639788abac8a1c3a451c5990b22165c617489b80b65f5a3ebc7d71bde37b244ac5f9210217ea447c60f2bb5208e2bf812721a10b7e141822684b7219412d421386760cf416f821284b7208c590830f27ae2acc5a187490ce62d2c121825b168a5d6c2c581591dae348c771826529423bc212dc679169219cc5a58b2110462acc121830f0e924f5c5a1888f003e00bc01987c907b62254bb7825b05be0d3244ad0f516820eec6b48fb702ea05f476e87d51129223e339830f0e921d1c499892f04b2223c0a08147006a1e3494590d0911f208c18787470cf22c8455986731696090c9eb87ab16921d241a38b2f168628c40fd88950f8e154c8758b41111e0eec7b982651ad122567a383bb0aa62d02447cb2106ea223c1af8f9b1b0609847bf488fa3425e2c467866683d35dbc1a6835305be07a41b9486586860c3a411c823111e2cba411c5a913ce442c0a497e70d5228c436086c31692208c5a28b21168217244329679168d223e1a3830e911b14d43ab48658e262d243888679169d218e302849a9047446c2cf834710462cba415c50d260214ec02d83d900620e941cf85790afe07bc9ed81609047208c30286731695208e5a088230b822d1a411cb4110561ac428689d50766208a415d0fd2fcd208e38990aa84971aec12545a5868e169240ec6030dfa253c350481b82e205cc67548198d5649ca3f4c71512351f6e6d4846d1b4d1ebe6f98f028f531ea43d78af88faf02846f78ecb05223b9a3e5d28b08011f2600f802f02991f1e06b926a8f5f4d8c3d483b515d91eb60a3814128ad1eae02d92548f5351fc9b1479f820a02fa3cec5810892132e265845e8f3713049a3479980b201540e24795877659523c6c12b2a1d1e262ef85ff099a15ea3c3d1f92c0a0d323bed32f289d1dce973823504411da602995488ec704a40ef81948dbf041436ac05301751a1694584048cd71ad43588b748cd31a9415b84d72815199e33386691a7e09847a1466984ca097c69e46679e7e34ec1318f3c8cc700bc00e823a8bbb013c04445dbade618a22b8c6bf04fa0ada2a9c6c320c1151e35886ab18d9147e355937689ff544465844d58dae5c7225ac6db24bd12b639585890ee5126e1dd89b689275da4b9e448b8466115e0a3831488a307ec1bd88090b921d4a204c1fb27e10fe637f85c725d90fce3a1817f0f4a229a1f7d73d06825cfc1c5833900b24da21b1c5c706c50f9e1fd839d8b4215ea1b1c13d25d90d562799094865b3a641968e5f02f6345a196c17502de33ea18dd5a30d410bd6ab386092ba90b86072825685930c0c1c542c59b8a371c3ac8da284eb40a420d8db484e351147ac42558a1a5ec2128c5390629093e1ad86b52ab109061ad86b501461724aad42218d92190210ac50b2d8507761a9834d039f061cb4041cd8e1209f40aa950d06a507261af960883631c2c0a497a3031b0c541d99702831714141dd85c50a3d05a61ab95ba82ab1afc13e86a4826708cc0a58314819b077c18881292055031e36593a2818b0cdc19c83550e6e59c2042c4bb03ba219a03bc2e3231d01d6094973080bf03f40b44015897603d423685b103161ebc3d6882b0f0e114400380a6802703fc93c401188b61af4956400b802a372402f8cd11fea002c00981112f0a3752005c00b019a12ec6f280111bba005402f8cd123ce6152008c0151b92004c02f84b90aa5002e0088dd10016375c8a48314802301d46e78211002201dc3bb9147048e002c00980ed00be33440318155010a219a03bc0751b9e017c668803d002200546e4801301da036403f91c502e2102c6e6934b049a088c6ed8ddd25760e7c2ad88b880eb004400a8dc90026034c02f8cd100ee05c46e6934b00ea1ddc1268ddb018a1f248b6913d103a031c04a80971ba65f146ef40c780be334400980151b92) (q (ReplayFast.packedGroup 6 0x1e840118903003251040a685cf0bae17f427d848e92bf01c4037806d1b524c2a4acc9bd1206276c4d989bd1206276c3d09441026a123c036806b04e216844f69385108e21bc0118019029a173c18782290aa6234498889c714264db450247a19206123c4de80df01a601c4035820d0b9e0c4409a895913b61e844f685a11cde0c3c4fd85ef045216fc28384490eae0ecc31f86a90a4a590450247a1937a240c4ac89db01be034c1068311037204d42e781f311ba01bc03687a102b2259c19b835d12be21249c289b38b8a154c4e3495f900e3ad441a89508f43162c0f9848f08162374038806f00da01ac77c8d171db63bf40bf8df10bee1e843d280391df6210c40384b9270a1d442e2837f04c6505a4acc9590632037c069820d062206b40708373069d256606f80d3041a173c481848f00e201ac4ac85a11cde17bc22487570c72154ca5a4959862204d40f98903137a2374037806d12b20cdca14970f061e0d7438b895f0b2e16444e5495f8e7a227c454884310120dec75a874f0ea2257c88b97dd13c1257e11489d3126e564411a89ce92b3469c4af895b17621cf444f88432fba17142a989589207123c06f80d300da01ac481820d0b4e05241964903891e01b403585a704e1123e4de88dd00de01b403581232a2e123c4d9943129ae0d640fd97f51d7e603c4818957063a53924d9d4d5288204d4a8b81230b2e1d0c44f88431a122682497c6472249123e24789bd2a2e237406f80d3041a50c40f9812329aa165c4818957125e54547ae492f876650ac4cb86cb210e51ca481c12300de01b419b835d27e21d3c1ab892f2e1e0c3c11a89a7045256444d1448f891e26f44d98ef300da01bc6d4951701be034c038802700320834a1894d507b6165c4818ffa891f26f44d98ef301be034c1069431091d240e2f695c4891f037c46e89bd13663bccb8c806d00de36a409180e100e2240c9ec899d0b5a3e042474ef3a8825c64036806f1b5201ac1388ef30a6e4f642d64ef380da01aca4049b3824601b40358ef313463bdc13889bd2a2e048c4ab88dd01be034c036806b03e60834196814900da1c7c03794d50b2e240c39e8efd1f5a22a418e975292070b9c091890313660bb411a892e9def26f4a8b812312ae1c7c2c2873d113e210c77b968f29a93bde091895700da166c4ce81591dee14dc188491d86e60d7c48e4ef3804e188c7798f9f11360c427cfc1230c463e7ca6a8fe9133a255c0ac89bd2a2e01b42c88efc9fd3048c4ab89bd2a2e23741af859b2c7639ba779c12312ae038406f806f00da3bca7cfc12312ae038406f806f00da009c00c851907b63bce7d28ef7063a0dcc7f949bd9f3e237407080df0cfe0dcc4de867306be048c03789a7219e240a4dec67f2aa526ce037806b2825265e4de89b3132d261601180192de205324bfcef31fd2152c7f84969af7e0d3246ec96911ba19d44c248dd92fe2374187498d89f61bd24bfc229236625a433d897f131a1c6cb8d51bd8b9652ba8ddc5cb0bf126364b4867f131925de18c83488c1b182c306497380de01b4a84834892df09946b848dd81c6037c8dd85e3237a26348dd897711ba173c4b484fb0bf216142d3905312e6227c42185cf0aa64c444b7818b12fd237646e8977237725a433f898d00e201ac27d85a12375237646e91bd8cfe25a246ec8dd069146ee224867b0cea0ecc4bf89852a7246ce2a9896e91bb23741a1898c91bb46cc44f884311ba25a406f80d3041a463c4b991b98b96595a8d9c34320a626328d6c28306a5469e38e871f12bd46962e98542a323036405e518f8b8e04f4bee518babee53ea505d2b1141608fa8c2c09b29c1203626996448a9311ec022840d072a152440683be9c0f024404b8e06a2e3131c1f851678e261c546495161896e11b4271919101513f5e2d38f158b96150a775d04d0a8137deb1797ae891f3bac7eb448d891a123a6f9c3592a4d0eb61d6932e8f5f37cc3d78df708f63c52722ca77150629e48038e449dd73f542a58eeaa2b30d7c1ac91b4a06f12e425e84b7206d349e020819d269120566938814a2af13742f15151897a13a20f2c60103ca17e289fc5a30bf13b3e98284fb1d9d44f60aa84d725b144ce828870ea25f140437a512380fe3b7401d800a8ff709f43fd5103ab6e17f2880c7112309049626b8124a1ff3c7c95b9296a1ef024c8ac407b896e03fc03d91baa06340c484e50e98b92171453450d9984e172453750d5aa9e171c2e28a82a18f0eec9ef4bb19762162c2cb8bc497632ec42c88bbaa18b12f4a7850c3812a0af440b4e0d81ee03bc70650bd84fa5c922edc3570d660bb411585daa17717141dd9543093542e61ac96fc9b7712bc6dd84a8a16b42d463a86b5170142d635986b116b9207eb3e8b810d5e32fa210c58721aa207c21050b18c0a4f32852c35d2369424e389966aa1130e7cb0150818bc26032730c5970b3229a267eccfd02ea3982832ce5502f233b282cc37b2073462c8c05031ac06523a815c05d0c7a486a814c35f2201407604985b1098221827fac50d13a93f86bca820d0bf53f460f996d89f3704f44e04f7fa0aa4cc27b9cbfd0d9e2ffa726d6030afd11c62388479090639322aac50b0bb21552689c6b11a25134608984d09e4716fc79148bb8e4222ea065c2cb01953d7e26298889eb717049c54f59897a) (ReplayFast.packedGroup 6 0x123c0368139061a3972052c00311ba0384069806d00d60c247ae82ed2f16029469f8ebd02ea3d42052c11f000623742478f5d05da034c070830901be01ac012820d014a0c340dc81391a9e0a1435d96f08273000c037813902ea3e141308fa0827301bc0368ecd04c23b6208fc00311ba3d7417680d301c20c24091806d00d60064012823b134608ac6a88ecd02ea3e12052c0df01a6029410640cb9a9e385c0ba87d6814b0c5431d96f0800756b431585a1121e18acad685a71216000c052816b0c5616144de89612b5a168408f889f10864e142e28553120d029631595ad0b4e242c001817f02a605644b0871d0c5616144de88dd2b5a168408f88a91012229c3d2889f1086227405287110246141409c813f1232091410b80cb0f820c2c03080cb045a1f02122c9bd000656b431585a112322374091858512c2029408f889d113e210c45387a5115220240bf8159027204fc28281530e3a1c44030837d057e085c12387c1061608b644c860b11961d9209cc71d027206120bfc62b2b5a168448741398e221e849c2850505961d4410b8523048e0dfc01f91470eee0b1a08fc73d1d621c6c4f240f989720faa052d5ad09f601ac037800301f205c431595ad0b4e05ac6b788dd03fe029446985cf12c21d5c08f806f00d6234c2e7875728da35b208fc06f00e201ac6b58123023e138c41d883922c62094bc084bf0e36445c485411f81a601bc0358027003211a4235846d1ad24cd466d40f98c56000c05288d3091e048c03780f9023e04e40b6817f1e9639dc07d830d1e7a00f43b5417f81c601bc01385ed1f923a4c0dc8e230072505c234846d08be3f1209cc06f00d634f42f68d72823f18ac00195ad0b421c1a07cc19701c601c4037806b004e3ef46b58f4902da17b47478fc1035a06e40ed8f271c3a048401c8015282e3eec234845e814b01c4037806b014a03e425c84bb1ad63f040b885ed1e9103e6038806f00d635bc7de8171098a3d2c2f68fc8814b01c403785f70bd600340b88f49098a3d3a006c07100de01ac6b984c51ad5000e315807100de01b40018edf001a131425c8ee50bd63b82006c06f00da01ac0018d11091e048c46e800d03fe56b40bb8e59061a3b2401e807f0efe20fc27d84e91dc100364b0862b0b0a271c38d873d114e1e94037806d00d6000c68880711dbe048c75d817f0bee00ec4e78ee0800726f448c89612b5a18ac2c2807100da01ac38d873d114e1e9407c80031a3a06043238d25088210ec6908d1b0972011c1ca81350c5656b446e85a70b4207e40ff89610b0a1cf444e871100da01ac03088cb121e242c37581390a0a5b8c10b82bf2285000e31595ad11ba03e40fc81ff03e6123c038806d02ee000c006803d014a39941868ed0814b16841f4890e801b18acad689610b0a237438d873d113e234c0cb812300fe1de43bf87830f7620fc052800d045a047c247807100da3994186934d1da108b6ad6862b12c2161409180d300e201b400c8287017a11a4279811f09d63c32052c0a5014e1ad41ab87110b0a01c4036811f1106110423e8f0c823f13142a7400d80e201b46fa84b9088237e2001c62b2b5a25842c288dd0e361cf4454880911a6065c091806d0006003403f877f107e047c1168245088213a46fc424580fe1de43c180910f7a02943c8835705960de2116c62b2b5a048c03684e90599047e24788d3061a4aa2006c48f00da00f401c800580160c346f540038c5656b42d389610b0a237438d873d1152202444f8843001a000c002803f023e0b2c15f83790ea2149c485411f92c21cec2478061102e45b44bb8246801b18ac46985cf023e191c4b0858511ba048c03f87770ef21dfc8a387bb107e08b43c8800d2a62091a116c62b2b5a123c4b0858511ba1c6c39e88a91012048c070806d05960afc122837906ae08b427482cd061a463472e42cd88823b5208fc8d3091e048c038806d1cca0c340d98ed11d6e00f40498791057e0b3477692931e2503e64b0862b0b0a1c6c39e88a70f4a048c038806d02fe060c01d80f91d8617dc2f68f0d1e2203ec25d876a81f318ac4b085850e361cf445387a5030605fc01d86470c8a274c2f685f7113a227c38888d32b5a048c03680610876276c78d8f051e3a13141ca86eb1dde0afc16380f90eee204c87b92611d7215340d78217113237e408f80910ec1276e4b0862b0b0a1c6c39e88a70f4a060c0bf803b0246273a4e9d5ad0c56048c03684411d8a273e07d84b90ed5272e359921e91a756b431585a111a6272cad6862b0b56243c49189af1215272e31585a72b59265e09189b10b9e154c98889911346265ca9c462b8c56271e48c89bd8cea56b2315c62b12c3258449149b780da01ac72a89b39a1a05bc67849618cfe56b2315c62b2b5a245633d89148c5718ac4b04967829246924b0c07100d656b427d84488c571814ab8889f10d6210c1d9862b0dce26dc114874d2b5a241c1e38315121604d44adc5970a4d2566037806b04ca097c6b8492f816e1b2c15c491d8d62181485549038bae444a3d0c5891d62227c454884310124414bee448f91ba038406f806f00da01ac48187a104e25fd4a17858512b2123c497891d12b524be037806d066e5c3c1ae892f13a5123e3d0806b00da123c4ac9441026a09c42c288dd222601bc036835d066e27041af8960891f))) (q (ReplayFast.packedGroup 6 0x9c0368675002e24642a989072a7201c403583b3077611242d3890a80db005c4914027ab5a005e0139517004e048c036895700de53542cb904f113e210ca6a81230aa62644065801729ae3c8c4d040cb8b8a008c00c8135029a149c2e793111a3d01be2e58757106a048c013806d12ae3d7409186c10d72268cb6089aa80db009c0658123133a1644001806f00da5944091835d222617644d040cb804e032c038806d0a1a1cdc2bf930b0b0a175c82b806d000601bcb2840cb800601bc03694d5019659442cb800306ba444c2eb834112bd032ea6a85970246000c2d6899d1d62227c421918f29ae0824001806d00d60d0413840a582b21eba012c003003200943ab839105560292013c027106a13ec001867529be0c0c07180e101a600642e785cd01761fec37140278cf6008c01385cb0032173c0a6802522ed009e27d80e101a601c4036806b004e006401287570aa6234498880bd050a08ec33a86ef0c420484a5a844907660c54298870f0e2e032c4a889432b822532090c7570aa64c443778019004a08ec07088d1050a034c05e82450b42169c0908135002e085c46b813d126d085e036806b1a9e05b43eb41218032009411d80e1050a034c05e800300de01ac0118217029a0824333812112a224a449d8937126a1714256421780de01ac10b824719ea097c67c424784c2099474542458006006401280a52e7908b62cb813d2175085e037806b1d0e33cc1318e8883131c642e4910082a7053418a41399a460c746d1411f861a34c206fc13d1cb10296988823a802f000c06980192dbe3d8c2a980bc801b162ca2a4003891e00343a480df000619d4a8b4003891e00343a4800301be25cc1ae858511ba1d0c45488092c1202949f88359023e005c33a80de823f047c06f40a580062374247800d0e92037c4b9835d0b0a1d0c45488092c12029408fc6751eb9029606f86750149037e247800d0e92237408f86810272037c0fd85a71ec6154c47288f911e623b4a9d88e281bf04e408f848f000600343a483490b0a01bc03680df140a2834302872102a60cfc39b89ed069a09bc13e8a130d9e4f44440887d10da1e8c43c88c529221934325875b04c215440c1417f8d9e37b20a9c0df091e00343a48139069223741ae832902a61ffc1bd83591ec623e20a9c48f001a1d24506872102720d242c2806f20aa1d7c99885d70d9a1b3c50992d91d4e27b40a789fa81bf00342c287431152202446e80df05ce06241be40df800600342c288dd01be034c037806b02a60834333822902fe4fc40c4c35d01be04e401188352dce0d3a0bfc11f11ba1d3c1ac88f32b2223b20a9cf630273000c247800d0e92047c34080e101a601bc035802700320094184823b0272199c2f985a10b4e234418a8621026a4284387871702a6254449b9117127d054e0128027023e123c001800d0e9201bc03580190476034c07083090272199c2f988d10c421a042d383150b42428438787170b0a23741ab82ed233a28146e48a0c8273034c07080030612123c0068749023e1a0446e806d00d6008c00c81fb0b4e04e446b814d05da5b8a09cc48f001a1d2408f86810b4e0064012823b01a6038418485850b9e234418a8553050a04d405e8121128624dc49a90bb0c0a2522090c06d00d61f5c0b88d4e823f123c001800d0e92161409188dd0cf61b044d889a70e8622a4404811f1eba46540fd96f129ad047e46e848f001a1d24091867b136216143a188a910121b04001806f00d608d4987920d014a199c173837f0eae0d6429a899729ad029646e81fb002f3d8ca6b400d891e037c069806d00d6006401280a5001a005c186817f1a610186b398e96802f0034001848f01c2037c03580171aba25640308d8c802f005c001848f01c2037c131813900c3525c08f4017801a000c07080df00de3d347bc8f8112b23e82006c00301c2037c0a982171f02003409c826304ca511a006c0e102a6000c06f82171f0201bc036806b001a3454688825f1a1d003607081530006037c10b822d1f02034c10681b9035a065c46e807100de01ac03080171aca35ac6958cdb288e0bc4175809303a648243c08867097200342f78f76802f03840a9800301be085c1168f8101a608340d68197014a123c038806b0242097c6c38d2f0a96062418c8243063a0d246c18677002e2792090c0e102a6000c06f8217045a3e0424780d3041a06b405288dd00e201ac6ab8d511a52152c17882eb0126074c090867f06920c648a784c50972357c2f78d5a845b000c07080df00da01aca2482451f0208b412f944c848b05ec0ba82611cad08b6036806b2895085e01280a50032037c069815302ff083433d8f630475054e247806d00d6054c1869065136d054e08f800300de01b403586672f1605f40b99723027f097c688411f814a1bcc33d930523721734a5a40a58246237407080df01a6008c00c80a5023e1bcc7b18f8111c218040fd85cd0b965b9c05d814d136e39d208fc0a501be034c09f811f014a3d8c001848f02462374037806b11c207ec333830d136d047e035811f014a048c46e80df01a63d8c10688e103f6352208fc003091e047c0a9816d02fe04e41868e9682ff000c247806f12b2098c7bc830d1d21054e037806d2cbe3bc208fc0a50006037c069811f04c63e7409fc6c52de2083208fc17502f6) (q (ReplayFast.packedGroup 6 0x4386018851321a1433e0128310a173290c2e38b8aa157171c2e28a7ca14b429459486ab1655429635786b3179d2416482959b182d41de18790770621428eaec95eea10326747e1507b81ca0a1483550778cc6604a835c36b069918b6380862ca0cb5a4c5b186af19213d467a88ba70b9229227a8c5c70b8a291a7a7cf510b8e3d3a82ecbef0b92297a82bc889118221d49894fd181463f42789cf1305651fa61da87e8a09f041415a504d87a60f1401a50498ba60524b4c92dd0a7a14443eb5043a0622d043568b4ca0631abc35a8c2a88fb11f45a486af18953fd6365926892e7183c399850d0b363a647fa83c512e540262f088949ff30424aa84e6f8b92170c5d443fda72e39bc1fe88229fef2a6c2e08a7c9fe70d6c59c4fe98b8631a27e8c13d00153f365d985c1174d2ac61ad835915613f26072836b21dd3f1636282b3056a3d8caa84fc18b7e2f1a7ddc1273099000e2e580029f6b27ec2ff4f9f8b8a17045b04f9da9c605327bbc05500b2071a78ec5151e393d768c9860109fa452a40bc38d0bf6205c3004f5195ea17245114f4f8b8a28827a6c6c92ae53c163098f049e97170c2e48c6a9e9314342cd908086374dac18d4f3d966e0d6c52e4f27aeda12aa78ec7372df53c6e51886b514cd3c4eaa882b49e231f5c30989229e0b185471e4efd8c2640c277dc5910b2e31fa77cc35706b228ea77bc5970b223202779c5c514fd3bc6356844f2ad532ee8cc8cba9ddf4374ac34eed84de0902775c13513813b96019802104753b862e48c569dbf4e1c19b4ed986825cf4bb583389dab0d041644ed18b7e171457b4ecd8b822a1a764c79126593b0e1ac97d29d7f0dbc1b880ea9d731b1415c48f3804223ca75bd671069d3ac619391a902c53a2638686190a7a38f60a58e3c8a9b3a242a68c4a8e0f1c1c1a74ea789e203aa749c025038d0fe61ac83f89d1f5f4cb858a869d171c3433285829d1315343568c269cdf3a647374e87af4e14f2741ce990b3639be1ec8ff49cbb173c469930487f304f41fc4e5786ce541cab14e3f868250c245bc6b5116d38f60a2803486c714141b14e238b8e16fc54d4e1d869e59c419f4df98d9a44926fbc127067937d6af5963e9be3542cae19682976316f42a98bb11bae37c452a85c917b137c6a6193892775375e52285c9173137261ac97929b53144c4ab4d898252053240ec35d10392ec651885c9168128365d88a0d14d9148e29190e91841360e538835b169535f65598d2f143d35b6366967e9abf0d5c67d464589164bec0c886449aa346d47e8916a912b14342e588949a9f166c7fa4895a72e166c44a4d2f86b656ea695c5d111a134a63588cfa9a4b13dc690c5cd0c01347e2cb8b9a8aa315449564d1baa0a0cfa68bc71326f1345694588b89a1f2e64614824315c9342e115959093b7276c3b54cf9933a432a3d8c7b10b7133d6434887527a133ce2868956984b1d5415c4bb18b8617246124a13af6a41aa506c5c114cd282e2a083150a22143c119822f006928160f0816693f70364073820c93cb27944f6c9ed08da11ac71c49ed9fee11ec71e4017802e342c235847b19cd279671f900908e63fe24f0d31f0c01276e2c289c693a716445a249c782924b748d2949500ba4f524decc4d0b2230ea4dbc591184526c6bc58f50925f4b34abf892e935756bc3e249a780320cfa4d1c291156526863e48314933b06544b286630629265e08380be932308aca5182ed10e61f4c824400380063baa4c2c003230925de0018df692e7000c8c549618006375a4afc0031b11134600184d08ee7000c3b9478d80061e324acc00328ad255e00196cc8f5b000c3d6477d80061df225ac003096925460019884929b000c999494980065ce203bc00300ed250e00192e6927f000cbbd42fb80060bea49dc0032e0124de00196d4926b000c7e6492980065892491c0032c5524660019266922b000cac2490f80065b4a343c0030d0d242e001945e920f000c9e548f98006474a479c0031d0523b6001918291cb000c99f48e3800635f2470c003248d237600191ce91af000c95e48d380064b82465c003258d226600190a2902f000c9324813800648123edc00321c11f5e00190768f7b000c83d40eb800603aa3d0c00320b900d600180348f23000c826477990ee59823bbd13910ed1dae2e78f6311a205423b2d0b9030e42941a7476186b207ec1bf475ba3d22bc2383d671067511461ac84508c8b085c96c462bafce29541ad8b2e8c170eec5334551a14e19b22a7c6b32fd1153635886ab1855148e2e385c514cd12fe1939756895b344c975437d8b2e0df2247cecb0d0111f635986ab16990fa62c2860087871c7c88043bd889e282a1becd1325fd0c8605181a886170a0c1a642f181824ee402a824a859b0304165c05300aa0c52123cc3906423132122c70f042f000c821412387762f6a090c6c32129038e0ef81ad04190386192976e81a70f0c88e40cb870a60e2038c55121fd009600181472b71008e09381628033578c0b140178fb6338a001c01700060d1c1878003002e0d1c00b867f002e006401185cb0eae1d2c385946f13a9008e00c85a9002d006600180230032009410493a680df10447da4025862200943aa85cb130901ae1ca83bc804f172c2d64017802e009c27d95ac804f009c00b806b122901b6363906080d7) (ReplayFast.packedGroup 6 0x46c2cb871f17f61aac20447f18b7a20d2190c6ab06411e964b9931317c51c0e1ac81fb06be5f0a204c60724ca41b21f9c73b2d110c8e11a96888643181cb4d906c83471ab467d411b8e760d2408d81a3159e2e543a1889f1152210c404832316560bb43b0832114a10c8e08d81a3172a1cec1a4832314a249cc1ae830f06220d3c11992031b110c8e08d81a30e86227c421873b06920c861889431026a2ee46848bca8347046c38f873d115220240d18321240a0c8c1f9835d0e760d248cc873b06920c3c188834d00b2518a1f9d27306f228ac1768a3e8647068c190873b0692466408d8ae103460c8438f873d113e1cec1a48311061e01648658129029a08a459e889d0fe221ac60b890528c64ebc314834d07661c0c1ae8d4f20360c8a190c32103461c7c08d873b06920c3c1888233026a480c0a68129069e0d749398a8d222e2a7a190c11b0e3e1cf444f81a314c6210c9018bff1e4630420d1ceff0e760d2408d871f0e7a227c454880903463d8c87a83210fbe59240a88b1716fe0bb4b04835d14850c861ab815116fd068e38f811b0e760d24188813502922ffc88b8c108237229c190811b0f4a1cec1a491990e8622a440490a507e6068c17691150ec2293a0d1d2470e8622a4404889f0f661c445178b2903f61d8420497d30c0e55141ae81a287e7491c1f948a78642046c3d2921b15862c7c35791151722577436089e721711e9608d83210e760d243d28a13114d290e187834d04525a42509ca131dfe4292509ceff2862284c1ab91151f825772509c1511651229e55783570d5e5774a188ac90b7e2b2a3d2c11b06422b0c58f91151dfe2e4208dc73b069250ac08d43f3abba286c2e18aca82371cec1a483211ec6290c5098743114e1e9444f88430f660a1c90191d32bba1aac3568a4f176a07ec204813d135e0fcc0c281ab02364fdc959889094271d3c1ac8a13149d290e1908f6314861cec1a486c528562e4430389e7171608b42a98b88a4df183cbf052678bba497e9eb83149297022c9fa93d72cc50c8639d83490642252ca1591998d82279c51d4b398d82279a45dc243117528ee8d2830f062257a411c8d8892973bfc19043c3a9425d6437a43218e760d2492f894b24ce2ac438f873d1152202444f87b3061e0c442a990cb00b204d4aaf818728c60d341ae8321078628ecb04919886432ac452f8b3920ba0c845f7526792961c7c39d925f0e7a227c42183490d8a499c4f38711061e0c442a98233026a0534094834f06ba49bc6848a9b24e70d64204526f951257242288c56a317098c8c5526ba2565dbc1a652678d8a1c7c39e889f1086297c4f38bfb1e4630324a5c73b24be0d249338f6328621c7c39e889f10860c44b788553026a1aa4855894b16c634245ba40c7a8e624d406352698e761422933d25f0e760d2438f873d113e210ca188bfb062204d46848c0ca4cb1cecb4d525f8e761c7c39e889f10d64976b4d9490a4b72c946848b26955347bc554525997d2113c5fc524f83e6258a1fec7330a1a166c1fe524b86b20d5c51a524786b20d5c51741a38452154c18a834f03462c8a5d8cbb111051dce9e081330ee5064e01481929dfb183c77e4645912e1912745c7091d15349e07a8d26a2a304048a845558e461552735c21b1cd511561818454a46303fc91850099e924022824d39d2091048627b81209c0f024c70351678e22459a49fc919127d19a633486a090571cbc41547958d621e5217ac6cf05e9093e2e4824ea18b0b0c86249298e1a24a2009c1d1002539ae00f8e6a802b075c00a45b38b8216ca91ac6bf2fa116362c695e09def3bdcbcf52338b824fa2918c4b92ebd0d960ec8364a45f0d44b9b48218b8a20823b9d3750ee548ae2cb859917b5488e5b1835717f5483e90785912429486e521835b163d485659a835b14b5483e1ab83590b2228da598cb3306b6296252bd20f14ae0d6c598520f86ae0d645195205a40a2cf41ad8a62a40b0d5c1ac8a3ea4071b144f340b5816a016ca8e51f195022eb48f7c1fb2a9947b602d83dca3d704ccb2643fb8e660fec286859d21a147a638791af0a625c128f3d1cf274147961dc8ba6a3c314349cb8e99028a255a661c0911985068e1488135030e068a8edc8970622051467951d9912e242a8eaca850b8631f251dc4091475474e8e985c70b7e29328e9cbb30b8629228e8d1d1153e170454051d18b86172463651cf879e0f0471e879120e9473629d85430a1e38f28e2ca2306b62ada8dfc357275146ce48c9178a3532d8c1ad8a88a34f557438743f98e220fe4b8b51058b9644127f9c5d31fe5469611889a09fef16446294fe99fee17247f44e45a00e39142e4919d8b86315277ccef9144217045124ef98b92170c57b4ef39df25f8c7794ecd9d9a2a342e28a809d9b171c2e48c5a9c8b1d448038ecd1c89466651385c915f12efe2c88bbea31f2a24bee8a92a31b1674983518b857e51428c2c3cf00b2150a8c1c1fb22b145de1a697f306e5453e0c8803483270d341a78277032603aa855d5b118ae17046434fc19f822ed2770d0ab1dc1451e27d85a71a6614227f9c1492d613b867708a889df35f8c5454ab19df23fcc52f4a1d956228741ab8a18a287450c51e835714c1450e1ac835b167533e667c830e82a700cc01880210476054a882c73307f6167428688232d61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c3288f9d06220e0c9be834f03be41427fdc6c5046608d47db8455025e0d1c33991090716449c3ab8311029a00c4094840507b6421ca6f82752c0a0d4c26b85cd1ff63c0c4f28c210b16308a7fdd6231ff62bc27dbc12f0b5a0d1c2f988351f6d11560978303070e0e1422a8bf9066e3edc6b9832d00b21f2411d866f0c6a1ce47ce4fb78b5a35ce33c9076825f3edc6b983470b5a228c097838f097e34c27eac6810e7218d48994fd385460d4a097cfb7068e35ccb9f8303114616b46988165025e198c33786350e721c3a7dbcd7317f239ea6b9c30d17f226a483b86790b5a09c26b1cd631ae135be5748ae72d2e2bca6b1cfb708363f1a66dc63d222901c66b48cdb1ae635bc6b58d111ac60a2c0384fbf848630a26adcd5b1ae13ef66b88fbf082a3f1a6c0cfd51fa610446c0406f80de3ef288ad6bb07b542e60188021029942be18a95e900b63622852c135234d40c632e87ca9ac34a9c1318d5b9f6e10447df4d57854258426a6c65d251642bc3e54cd99aae358466c8d4d1ab635543238548a037355c6ad840d1aa93ef67de8d6e9ff72b145748aeb10a22b927decd69081a35aa037c06f083610547d9406f80de3ef27e6c03b0072002a7e0cce319d210346724f9f880e09d27a5cd85081a361a786c41b08223c3218bc05b00ba0c5a769cdbf1b1a53346e34ecf8b1e2dca747c58f1619373e26785fa9b2f13642fc4d93994e17646594d1f9b9e347ca3e8d96843308646cb84131b25086620b82189cdf4f5c2ee83169c8b05645864e2395fa113c58a4bcf979e3fea6ebc5c7027a0ee4aa193d29a4b171c2df8aa09a3f516c2068d9090331c4c40c4bf9861e0c4402c90968ccb199419e4bcf9b3210448014bc38e2a1fbc43783b90c4e1c049b84bbf8b9616ac28696b10e5e57cc214882288430f942104bbdab261cfa5d8cc5f0b8629e25cacf4b14fd28fe3a88a3f233a29da5c9ca350b922d425bfc5cd2afa13dc77a81e522bd2d9e2e68d2509ee2b840f29240967b172c2a189d509f65d3c76781e522412cae2c88c60964b1aacaba4b1f963e17242e08a38963f28cc2e18b54944728942df8a2294b329642e18bf8847f21ac89c92b12c5a08fa4f9ce23190e170c54448f191e2170c4f94ae189ee4e94abe44c3a5864f441cb84c328292b267378a470b822932561ced31f992aa62a99648950b21ac42186270e021492528c3b51895292e2c484ac9493027404c82b69427171c5094a3f8d5a3a3a091c3b7024528be3a68e4494570854b2e4a138b7e2972381d76d08911426379876905710ef613c832186a65fcc4b242559fae473c0d1c22f0629046e08d81a304aa16442cc859717862e8c5dc92630b96353c8828bad294a0ecc5e99539179d0a2627d85fe84ab068c08d8597064209545ff8703151909561908255023616640d1871f05121cfc4548809077a47bc53943bd9a9e0ecc2e5871f0e7e22a44049263220a52948f88aa92a7247bc552428983462f9493191050b96353c5f98c1b294a0ecc14443218236165c2cc81a30b0a49a45ff8c370b9e0d7c19097c303e64c12190c1a30236165c9348bff06ae3d8c5b34289aa72305a12ac11b0b2e16440d1871f0e763024641873f1152202428491ef152d06261ac818883470a2408d85990b2e0c840d18b8b1a3e0954355867b17690956524835923a633ea0d1c321023616642c882890b0a0ef45098a2b04aa172ca528a451bae2e641ac81a2945716642c8867b1739284e5c68b87114f172ca5243bd8642046c2cc859105120ef44538d4f0766284c9f58b9e9427353c1d9871124c61c6439f95c1113e293c7618baa914f164452588a70b862ef2453c359177e10263558cfa877b2e345c38b911a9e498c88283b317122e4c1de8b8e8643046c2cb92691dfe0a2438c8bb51ec62c94b5a8ac885130c84204871f023616642cb8289114e492c39f889d20aa28bc51f8a130d5e28ac8804a3f823610241908289114e28bc38f873f115220242cb924b0b3241948808a3f145728ac2a985229457492c38f8a2b2201290e2eb957c945716f438f873f115220245154a3f8b2e47bc51a4a2f8e3e1cfc45488090b2e16448f78a8485133bfc1444a2ba77607cc8124a13a632542c367867116c925ce39d867b11450a2608d871f08120c842cb88a720ca1cfc44f886b12e6440450985530e3e1cfc4548809113e44e443590ab2d6a5704a488af508de4b0c1449682942743d47cf8b5092e70c84204873b24ba488a4b6d6b515fd229e08d85970642102438f922b16661abc39f889f113a44e482a88a7262619c45fe48a78e3e2ccc5fd96b515ad1e962c290488643102438f811b0b0a1cec2cc83210b961e9412a94a5208614243158a0d22011e9608d84090b2216643d2871f0e7e227c39d8711114e2d141ab850914d65f4c482c5531845229e33d83208f4b0c8408d85990b22102438f85850b96229ca528255165e25b4818873f113e227489c90550f49229e33d8bdc8643046c2cc84090e3e1cec388873f113e2274454886b20aa202428483211a9e0ecc9588ab1114e11f45d848a79562498cb248fe911050c8639d811b0a121c7c39f889f0b22102490783210e222a4cbe9855318c10c8639d871f06411026204873b0645102608d84090e3e1cfc45488092406165c7b191ef0e760c845444409a406) (q (ReplayFast.packedGroup 6 0x2564af38757106a153c38793b919b21c5c146836517490a361d989d31dd24eba128c0a5025e4f0444b825107a60f14146803484a30294021812f27822abc44b83470d020944af3831511a220d43ab814b0a6214dc82186ef1216336432f896e814b2abc0978315014a16142e58757247e1bbc30083b187060c72052c04304a21d5c91f86ef01490d9653a8c41169e5dfc0ac822b1bd502960978aaf06820d1c18a814b2bce20d406088d12782059415d836500662e946208c2d08ca02921b2caaf062a0c741ae8383120617f218ec38f05f31d8c1a742bbabd241ec4b242518b9604ba108c3b11b0d010e0978aaf068e010c10885cb106a172c5e793112bce4ee42cc8ecf00fa163c6338a99194e028c55f4211808604bc108853706290846021812f051a08441288834851b579c91c8249862a14e49884211808604bc9e08897209a04bc55788971e1a579c02193b906824f040b2834706ea1a04321828d11a23a1c3ab923f006a1bbc372839f235e3c5c32f896f1f7a084412487c122da1eec3f58ed31c664d3c70b828505760b6c17c978906ca3f6a146c12f04a2010e5578347025e0a3401983b10d02186c02185850b96275438589e7247e2b3c3308274808704bc18a831d0a6a20d4146812f155e0c5418e8535068e154c468923f07621a04295861b0c860d049e08165111a5c449be86ef0e2e197c32e806f1436010c2a48e4515a1010e0379649003e030439e889f10d6010c50d806f0a6a0dd41b291130bae17f4297c7631f850ec636086150c810c76146812f00660c544ea852f247e365c13a428d912e04bc786828d0b0a2752146c12f24062abc1a3812f112e361c3408f0d27820d042e588d1062a052c71e89590aa60c744f3868102ca1bbc3768d4d0e1e0ec450d865f089601bc14685499aca1a4413184151fc90a36722828c863b172c46889e70182592434087190e7a227c43589590c861bbc37286ed1a9a1c3c1d8865f00de0c74021c5491aca010c130862e9acb406c12f8d64863b01bc22581651436172c146831d2226175c2fe83831e02010c6d04d878d8219043098e4899b32b945598af3143e17241ad8cfa8493506c12482bf1fe1152603785490d22010c13184151fbd15260378fc119b2097c7f28d850a92361a7c2c22b116d34be2e48d2e9e1b143c724ce3d06292236446812e808701bc208841b1c921a447f28f8d207a010ca0d4f018706059450d83751e0236746d687591b5d3c06780807d06c93c0680690151fb260848084da19b3e10346d04e9daac60d9c318d671066d086610c86309d1f1ae436b8550955f04bc5578d6f8d72279a6aec77d0d012abe557830e9a3b1b94c034cf99ade359a567d3110dca1a0491f8d970cd92abe6ae812f16723f2467c4a1b9e023c3468e428d959a286c5578acf15a22b1c2e4828c9b6f18f4b5e4ae18d862b826b5cc670bb231ba68ecfcf1a3935966c38fe5081a36126aed203025d2f3e2cc8e8e85270a4c9b74ab99b5633ac23d8dbe80e301c46b244bf9f5a05d476d44779d3a2f3a0a9cd6b081e35a2097d26702a604bcb9e8477097e0c3c1a38f850dae1a0439c861104963e2c18a44bf88ee04bc1c3830e88ef04bcb9e8153061e0d1c2d688a31f220e3c25f84770dae1ce434086111f1e092a23bc153025e26841878f91071e12fc1a385ad11465cf46ae896f112e234435c86f51b6e34c416d88a30b5a16f409a923d1dae0dac55c890f2e12092c3d484769f23054c097830f068e16b446886f307020c541a78d999ba617fa097c153025e36641a08347070e3e1436b8fc303be3f527c2c6b9210e1bd26ccc311025e054c35c8059029a00a46cc838b03c6421c37a8eb7841612d26ccc3031b3136dea6297250d0136663e480590476053433c866f0c6a04a4a7195630e7118c680186311b3135be7d384151f552ade50f8ae715662b9438a88b6943312fc75b431f9b5a0c7c6db4657a3ca2eaa22ac6a10d46027c10b415382a6497c0a989a108aa195c1878315215e57a49ff8f79068e04d40948d79050a3dd42d688a3029a03a44b780210aa610047a782751add195e22a815313425cf432b83470b5a228c18a95e9026a04a40a680531aba3de41c7896f0696385c50c8ab70b8e2ae27bcc2ff07020a141a64d5da30e4ce41c7496f92de514c6ae82631f0925be7d0896f1ef13e3e6988f8b80b63e7278bcd5d1f2210547c74ab995822ae4b4b8ab69ae7016c1ed465782a60c3a22ac15308aa0c3c1c18835062a0d3c09494ca88ab054c76b937b13525cec41a8315068e48f402985ad29be0534095937d281a22642ff41538bba04bc22a8fb70cae35cc4518f1706820c341c19109222a1d5436086c30dca198c0a9879f07aa05946cb82752f5649ac9ff821d050a518ca5d82bb224201846de80171b7e36346918da3012e40dc0808f8aa2432bb45798a1f15e22b9c57286070459365e6cb8400a22b442478b86571ae6115409786f5222a1a048d2963d27fd0186890826300c14486748816d1dc5445688484550dea195c337937d0cc6054c28b51099af204ba78bc6571e2e1b0483b4f17825e3edc32b8d7308aa0e2c6bc87570dea16f478b83109ff718f413a4f17914604d402c87c9029a336c11d8f1704ea19bc89396231add35ce1a38d728caf04bc11a82330d8a3fec340908729be) (ReplayFast.packedGroup 6 0x17a437a89510af51cce02185530e66000cb5e8d4f20ed02be2a9804300060c0c18388970f12080c3ed82110bbe225483b93110be615ec2c080ae8fab177c2ff4789902e4c442de8733047244a4114800300860c0c44b87d5071a154c17f82e727562fe41888aaf029a5c2401888cb0fb61a1c3c48a3b0b0a240c68f8ab711c65fd43fb8cd70d6a090c6278d832bb9238e5228ba511c61d0a465c04306d60e3240bc3030006010c44b90770fab166c2e58816814b166c2e580a48e67010c18746659f3a2fe4332456188223e32057d077015e28ea108d217062101c6187831100b2000c37a86810ca21ccc8ed8f9c808701c402188970006045e2e786f108c652aa038c0431dfe010c038800322f2084410485cf0bfa15642b085df11a23d8c0218897068e000c48c935b022e064405689570d0108468e0804280e3010c6998043112e08242e791790bf607c41b488ca808708440368071068e000c44b8043042208c411c8a470de618d431e8235068245a41868229070e0b9c3ea858530224e5caa385490d22257c5388a45232e29d24afc8e30e8630b461c8fd1169d238e44f88a50fbe1f4413387f719ae0d6c05193e68fef2d2c1218b208fab01c400188970de60e1c2ff84638bc2177c3ed421180e20d04021834700060c0c33186eb0de61a043999129070e084436e866d0c36185c7bc421184221c34231952284231ccc387865321a1010e18a804300da01c40018347112e010c1089709049626841818f788f771ca412187f686cb388c58e4211a4de0842021c31500e20d1c34080030682010c8c38e6d2fc21f22021c071068e0c0c37586f30d02000c399838706820d9436e866d0e1a185c02146dd8ca660421b2c73306ca1c3433684638ad617fa1b2c733217e208a09cd3c10183052c67940718aa601c2057c6110d76257a038c0af018218ec31e8635046a08c411c80711af2082caa880030706080c1869397112e0d1c1a08a470eae420ca4e85f30dea12d423189d327c6136c0188513251647e43ea83652086336409c86dd0f5e05bc3dd413980c204e21b2c3650c2a2afc03e88e3083235dc6c2828b19c52afe2cc8ab893a715ecb65922e8dbb30842cb8c2c81830d1c34080af00e235e444b800313a6000c05780711af20d1c34086dd0682198c3ea926b018122ae4558da10822106c80b48aba022367420a900c8dbb1ccc32c86530dea604438787550ad617e2060c003068e1a0439991ab0e1a34743ab90830be615ea038c003112e02bc4558239046208d40608a4706820e3c895830d068e18f431d8abf2192118c56781170dea2264b0284db06a64a6c2a486910dba005c0388cd79f7e2e62567cacf071d2afe31a8f47157e045c48c4ac7a1963f244ce49ab8c2e242a45ac41d19ad22ae0578003071e225c1a38681115608bc11986c5159e22d437a48ab9356000c1a380af11560e3c44b86632ada432467781171232039c2ef910293570d1c3408003015e0e3c44b8ac7045e08cc4d58acf8a0213c448c4ac7800602bc1c788970cc655b489b8789158e18042ff81170eaa226437a4ac7871e225c55fc50112312ae62ca8b06955f08c4523c60f1215274e11782331357537c45ac65112151fde22782f4827304e46b8436584ea358c2bb88b506ca01f409ccab91a0e04e4523813d174d0d961b28d6313561fdc0b687bb158d26ae55c8139158d242ea7c8da9006922ae34087331d96185c7a388aa920720b4a0892f891c7362c674828b1af52236a308ea108223a9232fc4c5097636ca2a4ca1b111a05b42a4865e911b3a140b587ea8f831f043d7481b883610547ee47eba8ba34123e0c01702da1eee75598091d3d1b7636e816d02ee3aec1318ebc8dbb1b7473c82631ced1b76b71817104c63962348cab319b21ad4572465f9cfa104473f454982ee05c473184111cc90ff630b97e0815f02bc03680af07fa000c18a86c10b365c24320870d0e12184c67793110dea17942f993e3071e46842c143fd815e0d04001866f0d8215243208b3907635c2418a40af862a0ff44d0834700061a0444b83b1071e0da41b586870cbe0aec36294df0dba02ba32fc6b90dae1bd230ad3190b2a2da2057c36906d60aec47186870572537c057878d26f90ff62a9800306820d1c1fe86808a931c3438486131dfa0c544d588228a8300c41ed45338d821902108c681262214e410843659e324d14691412f9bf6206c7094003825e0d942998679025e000c1b285330a8243d41ea4541868e50c2299c0030b5a579c77f92dd1ec65af2097c003025e0d9429985410ce64c54bcb94aa8a83429c00185ad273a052496e8ddb04123bd450596df1eee4644200453386ca04bc0018533068e522c8b24533800616b477f939d02924b74bd1820914161c2c3868f770eae47f468e4365825e000c146d23f1a6504be2e78003a4ce000a052c6f10c01010e15d935d26b641ac4b24003955e225c0978043061a000c05285850b9652542a1850f00ba0946af383d8800708c431e8239000502965578043061a0d1c1a0812f014a094441a812f00860294af396bc84a31a043aa85d10a5a14ccbba96bd26fa0594a6f90871a6102965578043061a04bc2e5883511a215048658fc920a1010e0978043014a09442e59311025e2abc1a383150a62052c2e583412782059444b8681137a))) (q (ReplayFast.packedGroup 6 0x1802890c3e51c95088e388873f044644023eac9fb0fa944562d38f4aa2071c341094bdfa59e558c9b58bdea15f1cdc3184f7386ce4b3c7ba863097bf541419b4a6d8e221c6445e49b78b32164453547718b3226da334c10d0571149e13e8668878b172424342499dfe08862a982491eee0fcc39d85270cf616141e2866f061e3e2c18a97091146088439b8efd0e130c9c68d452784920c3c8c0889f108642bc11087090cf60f1418a8d3f0cde3ddc1f98f8b026a1b2441a83211a3616f413b835d06e2475c34386cd0dea0b9c7b985272d8a2f7c3b8835914f60ed45364f73a3ae3dcc3b8835915161b3c54650af84920f1418a87738cf65c221e2c3150d924dd40998773078a09e45234baf869e3f0c108835d0f422ebc7844d1b9a360d3a37ec93f22f114ce2d08d3284933bfc37e8249062a14cc1258ea08a670c3c18a87c90a6642ba7c5d36b2c390fe62cb83f88a67016c7c58d892cc90926124831502960514299889712851bf639d8f772d11164e2c99340845b08b42cb86fd09592c8e35886b316452ad635886b315693c668c0889f10861d3455791032d2e1c0478c8b530a4a0eec5b65109957a1ad457c51038e7e5a5c44f8f1910d62db424d8b52a19f19d400150bf8b0a11227adcca7196632fc7ad8c74a13f46bc75650838dd209d269dc71d1a7541ee329948ea0d74f6c30f8e3ca09b020c8b984aaa0871f0463a5019a32646e49eb4f8b8c223e2c12550178d7e085c04e8a46805700ac0168620a02b208457e5013810647d415a5011a35e3e42806c79f28d218027fbc82d28221a8a7f8ca2d15fa028c5604fe59a7e0c522a8c6170aa13f7e63a8cb3089e32fa7eec35705325aa4b044cf599ea52427eccfd92bd13f6eaf48d9d20a13f666ce899c9fab0d4cbf9899c9fa32fd460f844f18253ab68548eac9f9f1e64b0641a3a73a052450583cf0782068c01a4fc9817a015496e4fbfa28e000a7decc5d089e32627dbd54b2e693e86a778cb08e531ca4121971529453e468f698030629128636280d705fa0b6c78982b509421bd27c7cf8f154217045414f8f8b92170c6374f8d8456232a7bcd3b119493dde33d80029eab527418747798c0e5c4c3bc4f4b8f42180248ec3bb12393d065818b0f1e46289a790cb730146319a78cc6b30d6a318278bcb55095a2d82511ca230b86171c58040df8486056406f4f0189e6132a1fdd3c107f5206e7f2881b1e953bd6487909e9dd309f41904edf9932171c5564ed385ce54f2767c77529213af66428c9707ca30e275dc7a1089139662e58e592375091e51d82469d571c4c8f94ea5889e1bda750c7c91b413a7e5b48c5d01462a3a738cf211ce2002a734ce6928793a2e13d8a469d0b0d3434391029cf30eec67b46a18d421a8c30e845e8f1b00d43c681270af915c618a92fb036615c269fd23500a615c251fd6e31cf234fc0b68ebc84473b34803889f114228fa01ec03d04450f161e28e3c9cff180c97446318c620d3a73bc4b50d4139b61da83b914f939963598a32937b1cec2cc89bc9cc756447794e59ac423532724d5cb0b7e17146354e458dfa232a51ac6050c991c0e51a85c70b862d82254c703095128d651a85bf147106960fd81a49c471ac43a94e178d6a5c2a709d40d225d37ee600835716d137ae3358c689bb716142bd88a29b6713ec2d385cb1a9936a655786b10d6634245aa4ab79832487c5c0495192a22adc59f4da1abd236744b24ab792a22ada6cfc5cb13aa3a1c8e14d9d81ca0a14bf94d9798a230b42278c469b1f0eeca5b849a873b0fd41ce4d8ba53623d46c3c1ed069d3616ac891429b0757c46e988f49af716140a84d798a6e35926bbc82d24521a7a4d8cc1f06b22ab2097c12f1e820a444d8460b94d2182c5374d65a17235ca6a6c1e5041a1802692c14b12051fde6a68d250fed358e2df85c7152135368068d9d082e404a692c41d081e367a682c9e518e93366635959118d1238e6a088e31ea9335e074951a96c732643678c9696631bf445e4acf959e104c20f8db8959f370c20b903c957f3bccac890d4956f0d645204aaf955e1ac43598b508a9f153c61386b51691291ebe782b2947728ec5238c92955f2d8c35a8c5694b3349464685c3151d284e5098a58948f0ed41dc8c7494770edc1dc8c5c93a7492c598495f8eaa17e24a8c35b06ae2992481c79123cd238e2088f5691971c4ca924817a53648841a747f79b46104480c47db970a0d6c55646a789b6134c35347898b2e3fda1c4cedf0711117622e92708e672a2c1ad8b648ccb31e41208aaa87df063c108c36b069d045e2be84310b05000e933800280e34a2c2bf40438aba0cf2001c0710006010c9c7811722c902be187822f219d0296392824305e901c6021800300e25cf4b9f8493014a0e4410880ae85f7166c6c742118e6e418c11a8211302a2fe428a91ab0cca084a108d1eb1a9d02be02180a50716000c038873709265cfcb9e80af067a086c39996070c1e5f847ce40af80065cf439b849317f214346a793db215218dc11d40a5800601c439b973d008602941c28203015e0fbc6a79063046a47aa052c0710086000c1c6836d014a02be39b84932e7e5cf4c0a8f9d17f200a419e93670c1e3a2c83b85df05f501c60218003275602bc1c583910416080c10887890e661b1484380708f134c4436085f50be6) (q (ReplayFast.packedGroup 6 0x88c5f791811152202444f87b314fa0d6467d86a903fa592418a813507e507f61118249027207f418e8bef14fa0d6467d868305d6315c17d822c85d7088c12481390e3229f4a778c6883fb0c74124813904462fbc57c8a7d137e26ec08d8bab0d063fa41ac8cfb06be0d648c0905923ae3c2445481f703fa132440496832c120bac35b879684470ff418e82490272088c3a887190e7e16341ac8a93042a2a6a2c6c7190e7e301410a8c0c87fb092409c8fe919f61ab4111822d82721d3435482492302227c4218315026a0ff42c68fe51ef208b22c6c7190d52279c78c43fd93ce463a116c9e71921088e111822d07fa163412481391fd20c549e08cfb06b2225c55291810182227c44e9629154516361fe8223062a04d409c82491dc233ec1ac8a8913822a6a1fec22d044604e4124874f0d521d343569649154a460418a889f115204d43d9880907e707ec3b08ed3035508b609c831d049208b41f9862727b61b9c2c683fc8dcf4f6c30e88f11e2d189e18e824902723b847f283fd956233ea116c22d0a1a0fcc9ec83fd0b1b04cc9e0901687fb14349ec861d128e41ac18a42fb8a1a4f6430e873705f63c5c0688db2845b1ad409c8249045a3f945578f9b16e908b609c824915120c547758a9a844704e418e824913064174111850d045a046c60b86ad230233ec44f889d156244e482a93c102664c4c3be8c14845b0c7409c822304921cec2868983272e3a640a2821727b25a22111c31d049204e438c8bfb14be53bc6064139863a088c3a8822d14ae0c5409a813907fa0d6453c9181042a29ea1fed203163d04e6111831d045a225c18a90710e9e0ff41ac8a812302227c44e913920aa4c4c53f8139045a088c18e874f20e20ff41ac8a812302227c89c889d20aa4c4c53f886b0c0e0924313867514cd0ff618a889717e6460444f889d227241549898bf107fa04e45f443fd8e3257041dc867517b108b611183fd045a1634901835906ae1d4451b9053042a28e22c6c2230dce08b62c6889704460c5411683fd063a34941de87510dfd163644b822307e60c54116814b27820ff439d831d049224cc2c686c5148e09e47868d5c8b1b4814315858d242924ce111831507fa1d4418e8d3f0dff485482982151e790ff61f9831507fa24cc37f498987664faa499d3db112e052c481822506411bfe1f9873b07fa225c9e08315029614343be82490d010ff611183fd0dcf0d6418a81350e9e0c747838fe50dce24cc37f9181113e227489c9055262619d4545493386fa2a32373c6e70c0e1bfc53485992b7d1b9e546893314e50ff673f83f30e6e088c18a874f063a08b428693c10296353c1d983c10dce0ff48ec93eb18350ff61fe89891e2d08b61118315026a0c747838fe5064209bc11686ff24b25aac8c046ff87761e5437f95c0845b2ffc1168a629e0f0df44e94e7f87e61cdc12482fb04461d443a7831d024648acaa089d31fca1c64ae08bfe94971c745254b1f97d65a5c5f44a779a9e39fc9ed47f187761492111c2232332172c53b87f119f620d438c8a210b8647447838b1e94431c645408a212d6a28ca8cccd6f04453c5e835939694ef088c2e592fc84471fc453b82230d56316c540871929de31b253bc7f11e2e29dc67d85c30b8e315253bcf170fe229dc8038cfa9e2f092435983151fca04d455791650e32270478b516d84560a723f8d16d1a5217042e4871923a22894b5a87f11471464633a8a9ca2db35bc8b6518781464ef28b6d16d0d62088e38c8222a2db34a483cc5bd11a141c67f28a5687e70c741f94a6d8e2245641af907903ee07f45369071058613249ca4b93972617142e38a3292d308d44b447298c0a1ca216fc61f05bd3c760188f1c9d1307b474442278c36089a22ec61d08b9034e28780d293b7154c4ed513d8b7e5ada7e2c0d51f890d8e2c583628f63170c3d8501d83ae4072758c0ff233d3a2675897569cdb186c74449c7a092271a065c2d501951e562e2879485eb1c8417a46278c4e0edc7368a76a213182428585b282ab055489e845e8b1b0edc2c64e4582820c5218ec31d1c8a3b5c36691d706ba5cec36f83149c8b0c0c36286f51c8a3b5c3b483149e8313eca6f86cd0db2475c1ae973b0406235a722ced7062a06fc41a4dd38cea2a8a6d4c6bf13cd36667229100895b17141dd959909590c76b9e831c8a5f172c297431d800619d418e4d3b82b234ea146c5cf05192ebe1dd862e8a5f2344b24431d863a000c18a830f0a5e46e218ec31d000636a48c0889f04922ad44d08f4f061e0c5467d91c5026a225c6cc8585175d36664218d091e82344c57b431d80060c746d4824913420c3c18a8585112e2ebe7ec800309f623441908281175e1d8c6cc431d80060c746d4c5cf041213ec2fe85d71e120d748bc86ef2de10c768c0889f108636a412489a1061e0c5485c813523022274426889f1086225c00187190e7613ec8b68fd911a20c741c38381069e374c2ff85a10e72428438786032a8a08ac78b925b1a1213845af431d80061ae4884831ca2db04d48c0889f10863b84aee91a91a122a6c1ad8b749b5309245578315026a34246d48deaa2130d741b58369224a1e84ab74ab5956a442237ec9190df945962cb8aaea2c35884a49515f8b8a2b9a8a3c5c118a544ce0ae821291a74fb42ef88d2a25303d48b04dcf9b9e) (ReplayFast.packedGroup 6 0x4fc001834921ea0f5492f812f0e925bc4210c6ed0d0904fe09f831485c34c5420397971f6904fe00183490e92000c1a4812f19a6359428485530f92096485c93d72eb61a143a382e109be48fc2fa85bd21421c3c3018523027e28743d48ab508420d7c68b8acc8a4704fc50e87a9156a3704531916b1a2e2c3c2ec8b08827f04fc4b74509a7ae418c3a486c50a121a1212dc6f3057104be097831482df05bc74d412f825e3d8c12d812f00060d246698747134242e483190a10e1e3f94310425ba40604ba0b7ccfd02f605bc68c412f80060d243a48315025e173c00196f10dda079430081ad11e904be18a80030692096cbad8cd30cce268412c88b127ae000c2a985232f66153c0978a1f158a460c569412f8a9e148c45880030c56308c09786f3228249342f185fe984707cc3e390eb12de562ca7546678006377a097c667184604ba6efc5cb247e3962158d76f29420ac22a0c01d0a8137669fd845e85ab0d3416a91769b831c4c38a8b028cd3020c334808a9b6736740ca95e88d0b09d43a3868499a7000c33c8348827f199c03e81732e4604fcbc54c2382fa05ccb91978b0522334a4d9cd3129d63954bf681fb1365037e3e08b9915ca299c6108c2901be308a6a3ce811a8e05b47624d5d8e621d2a670ce3b19c2104471c4d3f8992131c8024d29803a49524a3c70b128d13167d384c51f5d2ffe18887370a1a4f6c0a5911917fd3366188805904622ffc4914c958c7a0c3a641cbe718ee30b25e7caf316362c347f88bcf224131de53a8b4f18b30bb445b42e1a49a1bcc7cf40e58e620b84188814501ca0c3a113c279044d108656f8ad708422b6260bd36b2c0e0d3218fc31f1b812ffe386861317e71cdc8998034863f0c7c20a841b20412fbe8278f1297bf42a44784bd38e6e5bda5dccc390b8a30b222dc4f30b9a169c8de84ab03ca116c2f14bb7a28249342f142578d825d847358256975b172c88a4ba78e62529a5c4d565196d2d6e30485b28eef1ddc3444b5780aa02e259ed0e31a112c8e3ac88aa963f435485688cb0c0a51ea57dcae3163a2c1c57e835710412b5657e8ac98d620baa40ec21b10392a2e03e8c3895132b8c1ac8a2c81830514060484d8e6a21321c6d3d92a8e15bc2244337866e4e1c1c64a7f86ce28865ef87351cad0b86510831105c229b6117830e94d31aac61f4a638e421c8c5854a21948e28841898a5f8cc60396b1f912726ae0cec0728162948f0c3c1888147028247f4b1f4a378c064cea510c7c905c30b84b0389c19bee58fa170c33b06720b8401149bb8116477cb5c49958aba494a4c1c26f1bd925a6367874f05d64c3467a488da0761cdc7b947eb911a1faa276d3fb08c9116e35e80d908b613b46dd49478e1a37d237cc6f90fe114fe92483d90a7d12c68538dd9096124de7c38f89082a406a499c5e32f2a03aa478d35d148d2136ac681272c7d1a9622a86a509ae01da40ed5a326ce1bd21d6c3ad1d951cf6893833c8e67136c224471f87720edc5f446ff81ca039c37146e786ce0ce2059c5d5016653a2256c0030e76048c2e782091f7e409c27d88d10e320fa439e889f113a21ac421884d0aa60c7411494910dce12b45d68c6509c231b2373cbb919061384645411f823e09c2185c30b126d164e3598f8c8247048c39d85930236188c7ea86d986925f3232bc27d22ed189e00184f529be1b649bd827d0c4e4b4a255c4f30b9a0f1c8de85a727423f5c3009829225a12aa2c9c5930247418c09145938b26048c31186568d6f0f1c1f946579fb2579c56389a08c4f4cac48c4593a432048e31181228b1b46041cd889d20aa0ff635f92d304fa2072111cac70271048e11181390b1a046c0918593027208a438c83fd20d9164e3a7811b0d7e279c1149181113e2274454884320aa202431391d70d9a164c32b84fb0cea37c437a8bf115aa0b9c8cb465782361cec26a86808b271d3c5c48ba90b262e6427d910e8c4f08cc1ae89688b272e9c32b859284471634091811b0446295c83c8cfa8b1b000c09181390452163435b822f04664dec48186750e32564431346b78272163400181230452564435b86ff1b321b9c1f983b323a2390c56446ff827208a438c8a2120da0d6c3038b5a8dcf3d447668f4f2d822e4a35bc003027208a435c867513ce1c64313ccd90c1729fca778c588b1b000c27d81230d56088c9bd94df0cea1b3438c873f114a21ec8eb835d2e7614bc5d68c77198e2bea297c2031d6d088e3598123164614bc5aa8a330e3e53bc55741238446048c08d813904521c641cd83fd8c060552091c22302361ae44f382230d6204e41149591024619d477991431a51048e35881390452564408d86832302227c435862f07760edc091860b132a492c4cc90e914da2e6a1f9c5a71679055613e92fb02aa5fccbbc422384461c7c00186b1027208a4ac8839b0e7e180c303889f10d618bc1dd83f3158e08bc9bd8233120619d464a43f3ab22000c27d86b911a219d46ef89e70b7a366439983031e821fea17dc3112f9a0c82175ca0f1efe21a2116d37b29be0b244d486d9041601da111c003027219d4114871904461ac41cd95910c0e2f4a111c7190d72279c35895910e7e2edc44f83bb2e0d07f613e8f1282730c74124813904462fbc53e8af9230222a440481fd0b7a07ec8ca883516ad07f618e82490272)))) (q (q (ReplayFast.packedGroup 6 0x30f45ce824306be3d547d1479594d250ac5a28a6b00062f74574823d187a5824401867911421e52535c00317ba29a411e835d06be2e741a6936b0c6129a60018bdd047a586457480df0686310439f88a9101229a41248235168a0bb43b08eff14d529a611e80df06861a02482c34301bd1e56ab88c408e5b3e2c70e423d8cde30ec11e86cd0dae30fc3398c410e32475c39f835d113e44e497993d0847b000c5748bdd047a1cb45a2835705da19cc0018bdd173a310481c9682847b1e54339866f04791e5661f867315d231043ca8b450e325ad43378c3a8e5b000c396811b0ce63102396c6bf0c2e5f04956976f214e1cb4620879580061e54b8e811a8f2b1cec8c0889f10d624141248795187608f45348cf6920b08a411a8c3b047a524461f47958e6a1cec4cf8315049204d461d823d187e33f432a82530e1e140c7868c2f0f2a241267ec7351c3933de1878325062a1cd40018bdd133e089c67b87ad0c3229ac71e83592f2630ba67bc3150e1e19b41d48f0d214108f65748c4118761a048c0889f10d622943e8823d09aa2d122a8c5cf11a108f6bde822b294630fc61e86b900061cd42a88bdd047a57f2678d78720fa17e2676c6ad2acd334e78d8cfa997709f4a9a4c7380060d2262bc1052aa12eae62786cf18a10bce07e8291241207ec17941658ace059258fc3572b992afe311867513b529460f680228f97225c3be479d895a046a3ccd65b23b912be04c809f095d048602e83cd28c50156059821d00aa234433d8fd880ab13ec33f812100aa02cc33d867528c63b94331879900ba013c3e5879d14a2541417d9137069d2946a318059009e0174059956d2a561f046348c7518ae53bc53e47cb8cf6518c02c804f00ba19fc05987990cc63b9433a85bd0eaa13ec09080552ada16142d085170f961bd43668dd105f628643e08c750cca127a3e5d46300b2013c02e87991dca55b417d8a190f964504926899d08be0d3c1ae87c118ea199478447cb85f6286424983810e720d3c38781870d3a1f045d58c6918c25ba4332cc690bb23182090c62328c601741f980550166188c33a9463009e0174389822904de13ec090867f024642d438b887110922c7c3e5866506b6294c5508a83151e28b43948de307c242fa3e5cf8f14822d745b48b7b07764c8a090c2290166015431186750cfe518c24981210f9629448b290b494a32afc6cc8b1e8f9708a405980550c4619d433f9463092604842108743113e210c3e58e631b311f2e3118aaf0d661ac45198f2316a91e6610e8fd88843188c1e5d0b5163d015636184f50cf6518c1e58055212904863a78d8512a102ce09084210d8613d4059867b28c51c5e507947b0c5d16d665b8bcd04862c52210c7cb024219d49b5867f28c6015402c804f00ba008410e826f0b9e13ec7eb96df255223443cc842125a218848aa818701d20d242da838d8e6e0e3419f45b58b9e23449058e1d0bf21c5c2c2876b21565924639922314a216d4b2e4a5190b2216c9648a508b6b54bc96085b519763f7c9648881118617649898ca498e742ac8b391010fde29467ef8cbf29fa32f23e5c67b0243048436184f701663bfca3141219dfe173c10e809d28c6008402a8e930b9e518c02c8421013a081c100812105ba12d4968442186963f3a090d46300b2013c02e802114a2175c2f785ed1e2a1084b7886b902424b4413a80e90cbb100c32e88b90ad61f2a090c1210d7205446198c4d188644f43a14421a8c6017402c8a510bda3c542f78201040e0154b6f804f0042173c09082291146177c47c86f50d721e640c38c7304ea1082639c56b117110868b3842119a529462e788d128c6015402c96df009e01742e7812104de3dd4a5d8799030e33b42c285f702a22944c478e990e1638746784a518b0a33dc85585ad2c9233c439b833f2a8e159c30195dd0e86488cb2e889f0a0e210c42b9139268216d42dc8a5118e6309c591868894a3113c5284cf7848e3f7c65994f7192533c608d92451a0933b62e791c10bf1334e6238c39048e31346168c510a0e33da210d64923024c0c98c922b113e0d5c4358883292242aa090c6792382518c02c885500060154027805d004200742e7812125522344100816125a252ec864831101d219cc3a4840304ea1082248c6c506060ad477394df0d4612447fc4c238b823bc2240c7152b290a7e38986b510d61f7c44193af09020a7a55ac8b32dda4fca531c055055e08ea50ed7cd298922ce25b846b116524ce1578fce8d0b34c472a86851bc205e468646859caa33b467846678cfe037a251c4a30c01150e1768fdc884305bc3e08b9906be2f6206fc003069219cc06f413f83f65fb2097cd830bfe1d8cb5240df912e000c1a48cd3025e0c3406f90f5027e1cac2e996bd0b52150a09fc12f00060d2406f8cd30e8e5bc47b186b90cc63b9428b8eac81bf000c1a48749025e000c1a48cd301be579c09f812f061a3c5406fc12f19a6000c1a480df00ba1d1c92a40df943204bc18685dd00060d2406f86850842421c4d945239ec23dac2088d4881bf04bc50c830d0bba000c4d9800313f61f1c0978cd32d4a261408991771e06154c50c830d0bba52741a4874701be14262a98dd8827f5dd491c8747129904be09792dd027e04bc2e5923e827f000c1a4812f0b9616a40f28d4d01ae0364499412f99a6) (q (ReplayFast.packedGroup 6 0xf5c1c5442187962aac210838917aa35bc65b9383192d10861c48bd50a8a33042a98c7908e23bdc210447180060f2c8dc867b07ae32f21e5c0030aa20f2a163c0030b4214cc66884cf058d10864288cb687132ba41b392cf08421cdcb9f83412e7a4dac6ab838888434b3c1b3834126d60ce21c5caab07162c6c11580032372325c2e4813d196e11a4a3d8c970d665b6c423886f0e2d0f5e5558b830aa631e40f98b1b04560d6c001846901460f5c64b947b027a4efc2838cb687af17246b783f319820ecc3038de5089e32da1e5d6f10eaa1b041048cbd1af64c121d8cb1b05da22dc1c5c55318f10b1e00183ef09fa1bf214ac65725a60b8c32242938b4a000a043c5d70982411203bc35f158901862fc807700c2442c00185cf0bfe04bcb5283112a0a077c06f90510e5e15f2030c077000609a403085f90b9e17fc0f986cd17ce29d4043894f1749021e8dd806100ee09a461c871500062f9c2fc85cf14ea0d64579957d185a16f42ff81f3010e0c3c18882290ec631dc1a9834f285609f41ae8fb72369021e134806100ee17e462391bb1872141c38a800317ce173c53a83592afa30b414985bd0bfe27ec3e3813d010e0d3c1a681870ec6077cafd83151f02235c6288295058d021e09e871506b207cc1ae81e3065211441bd88d70a1211c440088432db501de375832f0bf219fc03b85cf0692021c19fd505064e0d3a043c5ff010e077cb3740878bf21d5433a85ff0b9e0cbc4fd867f0f8e1b8c03b83490cf60a4c13480610b7a46ecabe81f311ae021c186833f154e324c09e82c7052a1fec7ea433f8f8e27ec33a867f0dc619ec19f827d17dd0cfe11489510795021e8b38315010e268409a90b912a242d4ad18f91089260dc39b980b067e140c1ae8ab707160ec48da8b3e876308ac57e8b07218e28b21c5c95108410cbeabe85ff040601dc44b820b096a19ec33f83410cea0a4c8dd832f0892136c3c3432fa022481c7c8873902c20e7203bc2930bf2173c8dd957d0bfe1bac33d830f06220164197820b071605349c08077240e1cca197c3110ec619d433d83532f9a27ec3c342938bfe47dc2ff9193062909a68dd957d0bfe102c14994cf08160f545ce82688527102c2fc85cf0eaa46ecabe85ff0526533c20583b108161904841861327c50a4e20585f9237655f42ff93c7046a08e461783d719b618d4841815b1246102c84193e30062000c1a485cf274d033606696a480c301842ff957d0bf2173c09c875523761b343758293000619ec33a832f0246225c77d852f23ae0d7423f80551fa911fe5f791f9069e136ca82857a865f0d041b3838a852717e43aa86eb0b9e55f409c85ff05260cbc5f7834d2fe60d4cace8fd520a20c4431a96ee88f31bfc709820c865f17e42e7957d0272087416e809d00c21cec8dd85ff052a0a1411989fb0f0e19d4328890b11450a5604e86d70d3209f402a86811246228a149c73b069204bc18840618dd617e42e7957d02721cec8dd85ff00c2102c9e383d704d218d431e908302b64f8c4918c7321720c42134c40b07aa1a0432c908280c317e42e7957d027248042ff8c570b7a46ec36682690cf6018438c849f08fe0cbc7298fc71fda36fc01c918b052a0a4a197c4bb08f238cc274883b0ef63b74891824d1c8e0164903814c80c317e42e7957d027248042ff8c57065e47dcb118c3b08f20c3403095051f850cbe2fc85cf2afa04e4900847f065e30ea23fc5f90b9e55f409c91f70bfd0cbe2fc85cf2afa04e490085ff18ae1cecb11830d058e11e4719847f04c638d47f784bb09d220e43c1806113f60cbc1a4447f8bfe55f42fc85cf0272315c23c8e332c460c3439d8fcb1c4212ec27488390f0601844fd8c3f069111e66c68ceb1b8a31046b842698bf2173cabe8139240217fc62b82292376000c9e38743113e229442187d108fe0c341638479187630f46c6826919d63714620c0f3057e019c04884bb09d220dc87b88671a72076ca828d22987b17fc2fc85cf2afa04e49e38c3b18ae11fc186873b1c6631041318e351fde12ec27488390f0601844fd8c73065f54141978c3d1e6131062ff957d0bf2173c09c8c571c664f1c61d847f061a1cec7e58e21097613a441c878300c227ec6398c3faa0a0cbc7948c3d8a12349c6de4c3b9f8e3fb41318dbe88f32b945738a1f15d62b4c9c6934108f2120c729447fa0163904b118ae5143e2b4c23f938c858f002c7598eaf1a0e3a5c25d80f51f9a13a441d877b058e3a443e3972687af006c01683d727c6420a617cb9d17bb18f41ea4b9d973a420a5e7cc8d18de0ed46234b9d82b64f8c9b9872f0062144c2be81e1251a05825a2c39708e61e6cb4f80a687e349841f88ffd0c8e3e924b7c96f179d2ba69678283112e2d1460b834115d25f32373c367215e1b9a5a2c6170e6a5f1c44b836706823b6438787bd0e0d28861b3834114412ba630883412e7a248c74e4a6b8006046a534c5d902fd267e87e96850a4f037ca18424b8d921844293824a88ab0d0c5d3423d846a09220bfca6b06ba08f461e8795187629a4001899f061e0c44114805902fe0d4cbf9812905d630fc35c82171cee115458286cd23ae039462042eb8d9e1aac175417f94d60d743ca8c3b14d208f4b0c8c3d04de5f340bf8c3e94d729ac11e879514d203943404a6b94d2000c5ee8ae9047a) (ReplayFast.packedGroup 6 0x1fc7d88f93107604943bd80b18162125c6e88fa51aa60932229cfaf01e23eac25d84530f1620fc03f44539f5e00042128fa908a6359c0868f9905860af47d88f930d364302229c4251f5203c47d584bb09ce3e640888f4508a605dc74644e7874e0ec416182bd00fe3ec47c9883b024a1dec2348edd05d22242263c19b1e49114e7a2807301aa131a212c0f11f5612ec06a8453107220943c184251f32041c088810d1c363d146b3846d119a3a34263c17d2fea3eb42b38022884b03c47d582c105860af47d18fb11f2610949f985b1093f0d2c7924453876203c47d580ed09c611b470d8107305e3e62000c0f11f563ebc25d80011c36040c082807f1ace018c7a280f11f5612ec076883721ee05f4bfa8f25283e3eb203fc3b101e23eac032c0ed09d100060788fab1f5e12ec1d880ed0122000476d806503b6127a000c0f11f563ebc25d83b101da036406b80d100023d14085941d1ace3e64031803900123ea41d3845321ee3c9426391b700fd131e6b380d11aa604b494d96710e6e159c2b78fad12c213060bd8e8c88a70ec40788fab01da20dc271915108f63ec4212c0cf1f4900266b3803900c63e6404880f11f5612ec1d880ed08da44a4271828b106e3e4c87b80851e4a0d2c7d14001812203c47d58faf09760ec406b84c10a8a1094405801300c600040048d67021a3e642638fa908da44a4229828705220a2c3418f7125a23e4a263c0631ace10d48534425876203c47d580ed01b220dc271847b08da3e947d492bb214e3eb4215842489833ebc0e8809101e23eac25d83b101da130424fc867106e127c27144c183e60ec407880631ace10d4681899a876303c47d580d908160ec47d6841f0832104c6b38fa51f4e0434081810b073e033c7cc8e1b1e8a10047d882c3098e3ebc0e888b9098215bc0328eda898f03c47d583b11f5a107c6b384131f4e10647d2840b02163d1494c81731db511062208e8c898303c47d584bb012203b4908849f88d211b42c08fa88763130420580f11f56036426380cf02b619647d285670abe0ec44168edb1f5e0434081810b1f5227b48ae80651f32386c7a2849f0f02202c0098f3f057a1a0c8fc8f92898f130406c8fb1098e3e9493d86dd2575133e3ac8fa2898f03c47d584bd01da106c6b3810d02063e6470d847b09ce127a260c40b01e23eac67c8fa7081a5a1c7d2449f9e6e45d47b84441832e066c21bc9651e490fc66e88f92822b008c76d40f181e21ba47d840f1821e359c0898f45086e3eb40788faf02135fd40bb85631f763a32078c4371f5a03c408a8f990d9a043c6b380630212386c0898f4501aa13240e8940722c611041f893b7021e044c06c80d52fea159c92b43f19ace3d14bfa81771d1a008c2a2856707e23e9a23fc17d1e8910de08781131e8a10960be8d6685e710bc45c40a981520a2c1a58f9281e3043c6b381131e8a10842128fa7098e04547cc82c3021e359c03181091c3602440898f4501da10dc23f878f0f0603c4179447180463a32078c05d007218f42388ee5050e02a407884691d1a14dc5ee42f38122359c03188670fce1e3c3c18f991aa60bcc7b8447f82263d140e885eb1f5d11c61ec889b08d223347464425821e044c21284710ace5fd2238c10f1ace044c7a2842182fa3eb21d8cd671f5633e420d927b1f490e2e7a28d672fea05dc3e28e8c84431f5c110436b8b0e519a108c36b1706154c63c86b5076232f41088c1d16360bb41c58aab06b22ce464b979310021d821d8c211183a2c6c1c58aab0e2608ac1d843d78ba6052450543cb83223dec7e98e448717173c9888b1b0422307465e87130aa631e41c5826f06d62e0c1ab822b05da41a465b438b997a154c63c86b10e262c6c1088c1d069a0d7465b85c1163e2e0c1b5c6c506d60d741c589e7192e1c54969834f1982061c2a98c790b8a1ab444490ed2c1632da1b5c6c507ae11c419786c50aa60f2c65e82350dd60dac159827d1c250f2e1e58aab0b8e1082238c3cb1556480c64b85c70cf632f4210c5190e26084460e83cb15560d6419786cd0aa631e4a3d86b11662345a1e5c5cf21be0cba1b5c6811dfe3d3436a930e865f1b141c589e7192e1c541088c1d06d60b9c2a987572de231e42de8aab065e1d4c404876086d71b141c589e70dea137c27d84f718f20cbc1b5438b842230741ac96f115550dae64b8c4f18f20ed42e28715115e4f1441980a10ff62e24660432f8d621ab465e90bd1981084610886c52de208441b592d300060c0cb9d90870dea1e1c26e920d065d0dae1088f770eae32f40018a1106d20dac18187a10dea1b341c5822908e20f2c21082fa88e308449cf87fb04de33d4660442187160c341c1821104523ddc65e82a301060d4c8f186850b0a0f2c3138c79196e378c1ebc9e7192d0f2e108838b05460d4c1818a1106d6000c1b487a10dea1d5ca0692a4871708441818f7714220dac00183690f421bd4366835d197a0e245ea87251d520acc4c18cc08423000c2108cab071632f44538c9717060f2c555806d18f2028c35a85c70e2a0d6c09e8211030e4e4a108c003084232ac1c58cbd114e325c1e58aab027a2e0c0368c7901461ad42e385a106b628441a7821106a60da43d083d70bfe082c3cf8fc3120e002c3de83f727850f5e1ae88a7192e1c541c48bd50e4a59da1c5c3cb1706))) (q (ReplayFast.packedGroup 6 0x3e4c10e8dd105ba0a147d48683087d001e7cc8d6700c611ec022809100263d148b1877b1dba354c132917d1d1a016403f806b1f4e021490b93870e6e001c2b7856721524a2c3c6408580c63b6c25f8431010a43147d88dcd02b602661d59810810b076c0ab8faf0abe05fa035ce8d00263d141ca84b907da01ac78f83bf0e4e14642a28605029a4e1c49081ad1db621dc79281d3218a28d203fce8d00c600c408c812702523b6c25f8f2503a643147d88dcd1f4e0e5425c83ed00d63c7c1df87270c1a28d4490887680f7386c000808b088e10d47d6880f1f4d008e25e84bb1f6224ec7d740138002004c6b380231db605ac8a58e8c80cb000484c40238026359c000802300f63eac0328001211a3e94b388545283e111c8ba8d371f4e4fd47b88f991c360a4487f407b802645cc6b340659f5a05e44458e8c8047004c6b3800100ca3a340bc8fad24da10f47d28f251d1a06648d180730816110c2198fab098a03fc01180831c3501ce000808a80cb004c6b380011115004e0f9807302ee05f4bfa8e8d1f5a049c0098faf00ca159c0b281632ce221340738f25245a5db42038fa51f5210b42d88dd51f55019603981f32fea01ec6c3807b00e607cc0be8fad002613147d781d102ee3a34bfa812701ee018c1c581630e6e15142ae954700fe386c04c8053128602647d3830f21523c0c91b82a9129a3e4c7cc8fa5276e0194861407f824e058caa3855d0e6e3c947d780f703e600e40cd807f01423c941878147286202140e1802d013e17547d48b450c6a0f747d24085a15225844a683af1f4a2d147d4407f97f214dc6a7407b80e607cc0be8fad002613140bb8e8d2fea03dc0f380751c3601ec0cb950480f759c42ae929b024e01cc01c85450e6e026c7d3830f21520164788894d246e3e949db8287102a4982032d16324c1008e23d800fad423faa003c55f0ae612fa000c00f1f5a001c6b380011c36041423f4001800e359c0078fad000203c47d580d500ca3e9425f817b101e3a347d385730045019603d80d101b2000406b80651e8a23b40038d67001e3eb40788fab01aa12fc0bd8e8d0046049c2ba85730ada46bc4b080ab1f4d01ee00080f11f5611a403f4065800e359c0078420800f0354081810b1c363d140038197033e066c21b8e8c800f040c70d80f11f56001c7d2847b076203b47f5878b107e13aa003c0071f4e000406c839f08561972003c1031c36003c7d6800101e23eac0328fa5015203c47d584b902163d140818e1b001e3eb41d880d5246220ec41c91630f062334746807b000e0fac2a2854b022901ee0818e1b021602147a2406582163d140818e1b076203c47d580ed08f60114918883b1072458c40887832e5a01ac28e80a71db61464746819728e9003e000800f1f4e01ec70d80651f4a03c47d584b908f60ec407696210a8a138c8458f1e80cb10f403d800f1f4e000403285ed1e8902ae7cc8f71007a466c79b407f88da3ea423d97871f49019670d8d6701e23eac25c83b101da019441d807f1f4a138c054c46908da5e1c7d4408581da03544668441014d01fe25c847b09c901ee0008103020a004e7a281091acd003e00080d90abe10c48189314801310c42b2855b1a2900060788fab1f5e12ec1d880011f4e003c70d807f1e8a042c0888d671f3200e40098fa908da002489482e9282d004e0858d67007204447cc801301e23eac25d83b101da01ec27194171072354c3c18891050e0a2c1f8407b81e23eac06c846908f601ea03fc09100d203c47d583b11d62004c0788fab097602146b3810d1f320b0415e8fa31f2601fc41c88250f0602a47d4839908da1e6c24f40a981e23eac07680d70d3602a479b8f7125a20a1c1a584c7015502a6234847b024a0e847d2408581e23eac25d83b101da0364032883b09c611a4236847b1f5201eea048fa480cb01cc0f983b101e23eac06a80d122c605f4bfa817707163eb474681270046151439b855d01f20e4c4b0830e80273ec40098f99021a359c0888f4500d20ec40788fab00ca532441d86d3076203548b191711ebe151476d817708e101967a2809101e23eac1d88eb08027024403480f11f5612ec1d880ed01b2035417382c322a23ac441d8839106e3d143bd878310ce021487b810b007a076c7d18f251ace002476d80391f5204b4054846908f605847d283332c8a42a44a4400f80023e9c0348faf076203c47d58107020a3e647a2800f1f52025c0098fb105863ac2009cfa9073204147a281071f32040c6b3806901e23eac7d784bb076203b436680651f4a004c23484e300f620e416082bd104a3e8c7c996f5093d019625d803f116611aca0b883b107201ec1328811104a0af41df8cf51e7d004e7d48097020a3d140838f9900d203c47d583b100263e4c15e8eb08027041c08180f11f56004c01e82a301664ee201ecd671aa600f47b8400f801e004e3bf883f0025003e0788fab09760ec4076800f09d1004e1d880f11f5612ec032400f820a3d14081806901e23eac25d83b101da20ec41b91630162004c87b800f2fea3c941f585452ce102c60838f990206359c0788fab01b20b0c15e8fb11f261a6c05884610726224c32187868163041c7cc82bd1f260b0c7d881031ace03c40588faa800303c47d58faf097600042128fa9074e114c70d8103020e359c7cc82c3057a) (q (ReplayFast.packedGroup 6 0x1c6c5de864c813f4054583409d85a20b5204dc7f7058a40b4208903f0eb24102045c2512b5102167aa800080ff1774334407b86b2424a039c5670ab6440c9ec406b86ce3b52034c3450e62000cb9e8673052619f452f40658cfe000a022c6050b2500f61ab82ed06be1d7201cc5cd0b9e04e2011cc99027a2ab200ad2a31ec6012a009c4cd05e5003e0a68059061d001e0cd8b44800300040098f45002a359c01184bf03c23eb40bd8e8d024e485c0328f25007a4e1c39b800f1c3600e407780071f5617bc7d78045032e421c034830f226a032c44b8f991e2213447288fb11f4a0b0c5a2876f1f523e9c24683a7099501a62fa85ef1a9e143424e85792622367a032c6e701c500f60098f45002a359c01184bf1f5a05ec7469217000e3eac00084ef007a019404d8ebe80cb01947cc80131e8a00546b38023097e07840038fab09de000401e88e51f260af42f78faf1f5a05ec74693870a8a485c0078e1b01de018c792901d1f52397c780406580263d14065803d80263d1400a8d67004612fc7d6817b1d1a049c0f0891a8047001c7d580130bee3d1200ac0071f561114039400f800e3eac0098f450106359c2fb8fad097e05ec74686df09e60192003c007001e020c6b3400f801e005400380131e8a00042f985cd1f5a1b54260400f802a003c7d384b9000e137c0098f450002008c106807b00d2359c67c80c300d6000400a80131e8a008c1068069018603241ba800700f6003c7d382870eae0abc1568f991aa646c401e4023800e020c0098f4503c23b6c0038d6702da008a034c015001e3e9c25c800709be004c7a2820300f6359c67c80fb00d201ae896879f01723a34234801d00ae05b42718fa51db620ec1ca816322c615141f54069800e005403d8d6701f60dd40078fa7097201a415787571ee20a9c156806a80f74a8c84887be80d73e646a991311f25005600380131e8a06e4746806b1ace05ec7d680fb035e3c940de800f1f4e12e403480010bda3ebc3ab81d7002a3e9402b916f094e4b6c05e803d1f320a9c3bd90c31f25005600380131e8a06bc79281b91d1a01ac6b3817b1f5a17b47d7803b001e137c67c8fa7139e01ec00a8fa880f7004c7a28007037a1d5c0358d6701f606e474681af1e4a04740cb800f1f4e12e40348499297a24cc7c98d53228a032c7d1406b8106001a007c0070106003a032c00322b5003e00380131e8a003c011c7d91d19003e0098f451ace05b476d81e102f63eb42b3800f1f4a10c4b388f25214e495c7d484d91f5e00562d88ab4801f001c0098f45001e3a340b6817b1db63eb40f08567084e059c4a390b313ad003e36f84a5094e1d5a003c015000e3e94000800f097e42346b3400f800e3e9400780151db6004c7a28001087a359c0b68e8d0196008c071834e8047004c7a280071f4a003c00a8edb087a359c0b68e8d019614dc02d85f325ee1d5c0a6830f0c7e0aac3314015801e001c7d28e1b00263d1400081e100464e1c0b381632ce23a3401481191e4a06740328d6702f601ec7d6807f0b5a172c2f68faf002a3ea40358fb1010a0ccc267408586720e140e2820c80ff07840b18031003a059c3a295eb0c66352c1ed406580263d140f08163003a019203dc0131e8a008c9c38e8d000e3e940bd843b1f59008e011800f00263d1494d834f03c20584014838519ae2382035c2d709ae47fa011c0131e8a003c06590b6801f001c7d28e1b00263d14000908d1ace00e40118197001e3eb425f841f02f63a349c3921700d6151472f839f1f5251647d3406b80263d140118001000e3e948468d67001e3eb40bd8e8d035a3c9425f9387242e1cdc2a2805b024e107c0cb8e1b0072018c7cc809100d610a47d394591f52027c85b807b0e1a14342b68c951f5e02bc187980303ae518c2348495218a1a94b2d8fb080f7027c7d3805b0af2258412280ab08d25852035c06b029235ca007c311001e3b6c01181971c3600040038fa5211a359c01c84df00263d149c3812700b615142b485670aba0c3c8548fa719f224d4a2c8fa8801f008c0cb8001000e3e948468d6700263d140b68e8d035a3c940e985371c36359c01c84df087601ec7d38cf9097201ac1ea8469001d01ee6b380631f320244067902b1f623dc46a9977280d73e6470d863d0c723dc46a982b91345008e70d8001000e3e948468d670072004c7a28023081610ec7d684bf02f60784746820d270e485c02d9097114e143439b85cb078e33c4b9e92371f520a1c89440238002001c7d2908d1ace004c7a2802300d612fa011c001000e3e948468d6700263d140118d530c7a35e4746816d1db601ae0f0804580060832011c0131e8a00042f68faf0976001c7d2908d1ace018c7cc8e1b01ea024426f802319f2033c7d882c3008a379c6619211050e3dc42348db6808b075c0ed8f25283e3b6a011c039236e60c2007c0f52d42029a003c001000e102c20d808b1acd001e70d80131e8a01ec003800f01960d42007c0131e8a008c23d80f5008a065c007404580263d140658fa30046359c031847b01ea139441b802301ea024426f80451f620b3c43381d903aa3b6ca828f24808b24ec94985f300c1001e03d8d671c363e64035881100f6359c7cc8e1b00d60114003809d013e3e4c7d4828b225101ae23d8785104e20ec4488f371eb20a1c1458f711f62) (ReplayFast.packedGroup 6 0x47480f8e4b207e3dac8208fe7007e0e5c23981d1010e5c7c02f411d8b2e4c0c618844f184104666d88db51b4a33942cc859708e6308208ac1151b6236d46dc8d970b2a2d8a08ac1071b2e01f41b241079ece05f481941058cf619e459c809b00ae16b408281070e6e31cca1641078d823da459c86790cf616b4082808d0b061454289870d00da015c36093cf020e0c5444b87d6820f47a40a682390c8104160828b390cf219ec2d6808d00ae1b04aa386351ed24f3ca82830f23420d3a082cb390cf219ec2d683150c6a551a07fc07d163903ee2e5859b0bf503e65568aa1089e2a0a013c5fd004e17fa071c3b52b4d036e6468595188d032e53a8595151d026e33d808d00ae0144360866f22e65f944dd85fe811b032c04685e51401023604680510cde1bfc36080f90cf2023477f8057019607c4b9d866f00a21bfc07f867b262a026c07d806d0bae1bcc083832f03ca041406d85cb2b6a04641f28f6d027e4102046c0ff0cde19ec98a86790196026c07d85d700da0144360962122ae471c08a8107065e036c08e85cb0bca56d408c83e5207a41040718419011a408a08ec835019504661088c51185a2d6c62340cb8cf2032a082cc1f1826302c8848bf4819701440368105286e3ddc07f80fb0bae015c3608bb70cf63bfc7c789510cde4c54108872101b604540f881ef0dfe1bd42f585e712fe0464065850b1825046608c8ccf1aa104661bb8ccd239104568ab91c70de9042627d8002820b03eca3b40ff9eee4c442f28051013603fc08a85e10bbe0424360867b020a0474320830f1dfa0c548d08118823b0454028809b01fe015c084811d00da17842ef8eff020a5b5caff867b21a654d208cc05100ae047403696d72bfe0d32082c6351aae041416a41158bbe014433781090d821e1c37a41098d82421207fc5df0bc2014436088dd01fe19bc70940ff8bbe178446e8eff00da1b040758f130eae0b742f386f481374dd4028867b00061b04817866f013603e207dc0fb0d9a1b0407c867b00065f6207dc06d01f60454084811901fe19bc36083c305a62ffc12b40ff81f601b408c85df0bc223740838f770cf219ec77f8109022a19bc10880512c62015c07f8e952c0503fe36680010c8e40047ab8fff206e3f4404b80ff132e38ec2368c7b138a2a0c36881f724210466337867b262a042407d81070cf2084403680510bae2eac06d83e52622172c2f28b630b0e400a084c0fb020e3ddc33c86c1022a19bc108867b0bae01b402b80512de22eac7c78119262a1c8406d81090bca4c42084c21117560f9430081090b962d8c1b5858721ca213c5e788432d89046602b8119023b172c2cd86008233177c36096f10cde19ec03697e5069204642f2875682331cdc78e8f11062a54cc85c840304e9045607d85e70de104268478ffa820f19ec124823504920144001924d0236450431a81059246178a07dc6cd0d8203e684286f481b7036c65640579eee1b0402b93110bea17cc2f480610dea173c11a958881e34a0c83f80f081ef182435687770c9503d663d8bf50d9e1c843ae40f187561902071cacf2081036e304872118ce1fcc35686cf10fd032e60f8c1317ea182436785b280af015c18a80cb05f1015e33d800300ad026e06d80dd0dc5015e77f86c100ae1bd4278912f0f8e08344c2966e80af19bc02886c11dfe11e2028d219013608e407a809b0cf2007c078867b0cde038c3088f47080e1b0412486410636014402b83d31dfe228c2d6896e81eb03c404d82370c221b0432080570571026e33d80890cf203c433d866f01c618447a384070d82026c3ca80f52de2000c178862b0d2203dc374972526d603e412482292302227c45487df1086202407d8a312762279c5a140fb80061c4413780fb17b255e453340fb8d6a090414c82ed14a903e61088c2d169e29d45f380a305da38bc71b86471c3103de078867b0cf2026c07a86c12de219bc34880e30f2a1c8c17886f50d9a03dc11480f10d821bd436686790cf6038c04d87952de203d4001862b05e203e48c0889d20aa03ec08292d719a504168c088a91012228438881032af22f62081c5c90d6a1db207dd5f5168d03e66168b4f14ea2f9c05182ed199231da07bc00304922bcc6168b4f14ea2f9c05182ed007a337c70a8ba504c238ac7c58e1881eb08d4125409b8cf219ec071809b004e234204dc8d101e219ec33780e30c223d1c20386c10b9603d497c86f5225e179c04d86110cf203c433780e31e8e494475f87390a11026e36095550cf219ec451809a81eb03c407186111e8e494437482692c42178c0f58899069d03c630886eb2e4a038c33d80030cf21b04b46827d0eae0c242e585ad22c103be9268f4681c71b04b7886110eae172c7bb80e3062a1dcc32040e38462494430882391216305c49186c12de21d5c0aa82f10cf603bc071834f06a60b6c07840e38cf603bc3089251124608e436087570b965bc4a8280e30af6160497c86e900c103c633d8b051d8e335c9a189070f2603c42bd85ff0dd20972078c63d0cf61b042f880090dea49146e88d1f0002279468740efa4a2184449180030d821d5c33c8d832d15038e6c492450621033e13f95d681930c3c18890cb0252003a061c25514da349205cd0f526220f52058c6a119ae4b4a057c243000102ae926914111f102a62ec8c0c814f))))) (q (q (q (ReplayFast.packedGroup 6 0xc569811315e21ab408a8189143d04560898af115e604541149181113e21aca488eff00850456083811315e22bcc12480430e32570496e87a88227000c569811515660d5c089810715e608a412480430e322b94358813922024b748af4115820e2bcc08982290ae204e2089c1150226010c5798719020e1634572411595e6000c56981130086041c57286b115660d5c6cc85c115d5044e579823d020e3bfc348410795e643d450f90632302227c00380431afa04162e18aea81ff225c8a795e8816b21f4b13404381fe154c0838b9f022a041445880b516920d5c2a78883113e4604626804315d9041e08a810702261aa4b784115820a30cc2df8c42820f0d7c05a8b49020a22c4083411386be04144588c33016a2d2453785c70aa6153c083cb1f15d904162a9800317c204145cf835f0e4a02d45a48357184e041c53790d90146044c626854f0b9616a46a8882b201a037c6654113820e436405a854f00062f846af8b48820f000c08285d3133e3134468811a820b000c5f080b5169204146268aed2bce010e6138107008629ba083c2ed06ae172405181fb0ec220043d99107035504162a9918111421c4405a8b4900062f841ab8c270a9e041a05ac0ff016a04146268375018e046a082c0b506ea031c36281052de229ba082d0631896309c41a85bd0d8a0d644f388b118863bc43398c48818f20d414a92d30cae1b6c25040b580062f840828c4d016a044c3a680c682271b1496b8cfa820f5c2c6214105868619cc9d580e480871cc41a1910b10aa2194523814723fa010c91b41038e62442c1a185a30e0d03fe0018be0816b0d5c1ac8b4914de02d407f40c799f61aa4b788c4314de0d642e18cfb0e321cfc10a817f0206031c1a741038d521c6439f88a910120d741b7837123ae0de436682e70d0e1bd2063ca6f0e32031ca778c32818f3d244b29396816b1c6439f835d134a02d41a68c43227a30cc063817f0b364f6c74c8d4f074a089448a40c7842a17042a98c26816b173c1ae8759016a0d5c41a8b48816b310c1a6826f0b9e1c6439f88a91012227c89c80b511a21c6439f889f227211f462591010b5e1a2a05ac34d04de0d3c0c781911886173c4d292d304f209dc625906f184e1b2c05b890f1dea4ae425980c71292116405a892e81ff1b148eb8f090d9a175c07f8be12de21b144f38c3323ae1b3438c873f1152202444f8a6f06b25e4c82c837903e60b9c4b1912f03fa153207fc30306ce558c96794df071e09dc08984f1130903de356937e81eb08a41cd40f1a94627d445d40afa4c6116a052ce890c61026e60b8331066a5a8c383409986b6040a046cf55015d021e1a18731062e4952036d3c121a1011e7908a98808301040238ce280af181c7554051998e27d4a44403f89e6425404184a8804f5dbc89582b280132814bab838e800f3bfc00382490c6a2ce433c809b0cf6015c02880030236092411a82310472225c6d090cb12ee54142d689b2800f2ce433786790cf60234036805700a20844b728eff000e2ab45418a75151e2a8407c83b519da220444288451066009a003c0510cf619e477f806d0cde2ce41088087007e0264004800719321c5462883b51972141cb7280a52651002600189b0800f001c33c8051167201b433d866f0422021c01f8099193231441da8cb90a0e2f5cb7280570e9e50dc23a80a50a4a210442590550f7206a42d88def29860d74b9d8c1e800f19e4028806d0cf619bc59c8211010e00fc04c8007163a2f5c1218c9919723bfcb72809b00ae1b040049437046a032e639830e814b19e4028806d0cf619bc59c8211010e00fc04c8eff0045002638a8c51076a141c0529341001220cc00189b1115d02964238841106243b41e284850b72066c26f8415078634f204cc6ad0132323458387bb1775026635696e501322f3c1da844f15e602945d240998d5a026406585b5179a0bd403c80031fa1026635686cf0c120d9458a8ced2cb20264442819d2aad00fe0438b3900da19e4b72866f042219ec028803f160e2bcc58a8b1d076a032e09e8098807f021c33c8eff0cde001c59c809b0cf601b40288003007d026622796db04e633b201fd6e50132314464c8c1f076a008c2ca807d007d026610880991fa22f9c6098c0119da220442285951e4502661ac96e5042202646468c391d7a113c611873709da01f466240998d5a1b3c30487210e2a22f498692e4810f19e459c867b00da2bf46378c2d18ba000c5fa813d0b2a01f40fd95811a1101e636788bb2e8a542a01fc1fb2e95009e35695652682137c2c285fe8013104c2078484800f2ce43378679013619ec046806d00ae01443608007105a00fc17386f3279e0024b8490b90006100c92680d901ce08d411e86d512ca0adc108834f04de0d74013807917ea2a0c1ac80f480f3005c07f80638e421b3c07b402798a230b46cb96328013001c02b808d0cf600fc3798679004e17fc001930f249a002201fc03f0cf619bc59c86790136015c36086f52f2e03c494186351dfe144c85c962f0e1e31cc2bb8e7a80bf3984065403f8cf6023402b86e902b64f8c04c85fe800f2ce43378679013619ec046806d00ae014431181050bfe17ecacf86e90de6173c08a82490c7a3fe408c81071c1a00fc2cc80790a46407c725903f000e05c479c95051e1d00fe083809700c6) (q (ReplayFast.packedGroup 6 0x1c60a97bd1836154c35c96f117e234bc53042f182461e74256829485c7090c1a4808485bb0f8c41442db85c61a4a16bc6232e7a124ca3192ce834306848ca42d18b2e164457f42cf89e63482162ce691a8d0ac67fa82ad140220aa157c6c506062fbc4d442ad912e0ab4117850d23cd0ab618a88971fe6353c1e783c124c638f415686bf1d150ab67f9926300520c3c15786d5055a2efc1a442ad80520feca0682ad29bd0abe18780292782353c2ce850d085243443978ed706910ab621c8d4e8527225c1498034805300a415782d1055a353c39b850d2152167484f91fb02ba225c4a642ad85a20ab41628680855b3fd4286932f05a23a0a014c2d71fe60b5c014859d0e6e14342e5853b1d0e0f0415691d9055e498c16887370a1a4f6c36282ce8053167493182d1055e1cdc28696b1056246349ed96d10eaa0f3c0148a4919e60b3a16bc3150d8a4f6c16b8a4905a20b1471e861b0d010b5e9ed82d1058a186434042d3926e406c20d856085a34c3c9ed86c9046a292478242cf8c423ab400f88f0858b167c88542b187824632157d3970a1a4f6430e861f112e38f2014c43b055a4e5c0ae851523f600a47779219240d00a600e802f005218cc4bb42ad855a057439b82af08525d02157c43b055b00c400381451ae50aa6aa39308854f36b47dc82631fc50a4e10e952921990a162178f2682c30a14149977524720582151c49b0e02066a142c50d050a434214cd29b1b4e15ea0b0c1611ef90a1628a8031003a0a1498342938a1a4c1c2bf90890af90a4631e8e5082c3007401095af02c10a2e73888b51ce90a1638786330a7d088640697490af5079e91f827482a7356c0a9841d082e3eca069c3bb2c82066a05bc0070a9900fe00380b70442034c01f81e719f6166414286b70515079e1108599050a034c2e580b7007e16141489181113e215c1498f4325ba05240f391850a7a5834b2e8503030e574c82f866483cf4b740f3939d045e473a149cab1112e076c1de82548523166414280d30522080c10482932e9e13ec8ab94de852712ac4ce90cb02710a462cc91b905090a2e3568b2a816f034c2c28599050a088405b83cd13aa144428782490b2227ac3eb422181a600fc1108599050a0a2c2c88cfb0d621adc632428b8442166414280d30b221d3c2c29181113e21ac1458c0906b2063454b428b93d61d3c3ce85852e7a06340ed8a97045e0d6c5b8422181a64fac2c283b307e62dfc14283b70ee1034e96a89731df6181c355879d0e7600fc8c094d9113e08a401c973d275205a441a92f0816f1644652403f8516088405b85c1007e1614069859118ca26244b3428b81a600fc7a18599050b16440bf4221807e161406982211e8641244de4221807e16140699049016e170459540b7816e034c38c873f113e21ac01f822125be5242110c591193d02de01f80d30f4a164464d403fa7ba17043c480b70b7a161439d8efb11461b1c1e48671007d02de96a80b70a364faa05bc0b70b22451c63e40b781a6161411080b715c108861108b5f0e3225b2110c5850e3a57041d98b7e81a7161406982850442162438e828b2b820ecc39d8b7f145d0a2e64585c315190a162c882850b92170c62f85990d6e05fa142ca910b822ec435b89b681a716142c88221050a2a4454985c101a62ec2142c2210b92170c62f80d3193508866b191d481a7034c1e897b10a2208820a1c02f0286368213fcf0b1b5e05c47b2427394d2311a134c5cb0b9a3e42132c7af02ea005a130d7cd1aad097609481ad001d095e8ba93d7062509462868822849b3a8418a42399c1638442358e0e846f1b04362899c84273b046a1816d1cf907f60d485590ac6084a0fbcd810002098c6c8408b861e0c5c8d7808a83df1d54ad941e7a73a0f5a0f0c72f235e1eacaf395de83430d5c35987df03420c02080c22b1002200c43587cf2c024eba079ce33020203cc67441db8b96473c8e641bd8d6221ac2e283bb0379075e11a886483ab1c2c28689050e95074e33f85a9138e3be20c6c967029206320cec3410339071643581bd950a462431741a9868603920d2c30f19b2183c491403d8e4a00f20d1d49d05610676574888c833717143f841998ff241320c4ce3f1f7d02fe2e981a280833f2405f403b807601020bbc5bf24fd05ae2df96da80231b840084167afe63a120b2c7131239056e3618b6682af0b8c25040718a2601c209fc359034904b62e28d8e824b16546eb411588161852089c05d19b5041e1ac83f8820b0ce419d821b013648ba03bc10500ee15445784077820e04144cf8ae702262b9403b822900062b4c08a804310420d5c7b18ab2823b43f42934113a1ea041203bc10521ea04540218ae50d620474578810700062b4c43280770eb644ec089411d8aa204160828125023a037c187411d823a2b9c22a8106824b047457385cb020e16a40018a1f15a607ec1ac90091fc2175c814910b158904760018a1f15a607ec1ac87150b8e04f4575811d158a55348ac88010d521ecc421875703565b6c2e6848315c90476083910b143e04f42e3800315a607ec1ac81070b4605fc9d8884b10121ee41bd95d1034904663668490820b04143548757022a010c35885cd15c9045633c8106820b08a450f8107020a044e3398aee820b001c021800315a60d6430281051195041e579810715ca) (ReplayFast.packedGroup 6 0xd642e18093012203ec0ce41af81fa024c04b80911302079c35892c1077606bc42d41cb8b8603f40498097012216ec42d8831106a172c0e58981130e25d20e5c093012e142c048835902eb07ec3d8410382ea170c049809106b2040c049809725821afc41a90610b9626d2031c1c30126025c048809500c6221c44287b910ba07dc00381cb0b864b042dd85b70bae079c1ac86f729a6069c356924f137d079e05c80fd12ea079c4bc41cb81fa025c04a897d13e20d64a6985bd0b9242444dc40638172072c03181f78126025c4fb85c3258216ec2db89d913d2175c014889480c7025c04a8062839702e404b809510ba001c0e580638d1e018a0e5c0fd131627dc50183590b861c4c45786b10aa6270a0e1c04b03ee216c43e81c311ee4c6c00388ee838707dc42d887d10ba070c0e541f78172012c4758093012e4b042dd88e711d2079e2e582b08397012c46d86bf01fa237c463950b04fa1b3483080b0838f024c04b92c10b76239c01488e8838702e402581d7068623bc17d931b11ed06e633c89808367025c04886b1077612040d7c831078906763898e2282eb03f48318970817327f407e898f009623ec1ac80930122170c05c810390be03ee3dc81fb034d02e602588fb0b8603f40498097258216dc2dc89dd0bae142c2e589ef0b3603ec80497950419012e02580970126040c3ee90ed13fa02e402589fd02061f74876809701264b0473389dc8207012c7b1895301fa263c0488007140e4ef449240b98b7627ba055c34d22ee335c16d40638ce60f7a025c5cf106a03f4b78867f0d8602e402585a3120a0c42025c0b92de21aa40498095138e070c0d98063009602ac08194bd1e5e3cb420e8d2c8157012c2e781af0ce6079c300961b00424a0a031d6f101721aa44e381c30366173c0488095038e002c10394cf02ea067405581cb0ce6079c0fb83df07c22424031891e836718e41ea419d812e02440ba86951c9e05ec67341758122025466e817b1c51040e04980971e7634d40bd8e7281735bc40ba80b90b56040c0dc82cf092a06b470340b982ea05242e780b882eb052409a96f10d52173c0ba894b21ea06740d981c303fa07dc37781ca83fb23f4484890d12020d5c2e285950fd107de46881f700fa02443768fc083ef025c04880952a6e389c6738f7504c6387a0e5c097012202547168e3119be389420886952a6e38ba0e1c091012a25ac49880771332264c1ab82ed2fbe12020ced0f50b9e05d44a596f10126024404a819d038637fc7038e0319aa081c34a8f752a6e02ac6fe8e051c0210441318076833b43d42e78175028e5bc40ce85a3120a024c04a81cb297a3caa0e5c093012e3cca0dcc5cf0372128a0bad6f10b9e19dc2d58f5d020613cc16794ed0d7a11240d687d9050a136470383f508cd040e2d5910b0b9e3d740a3819d02ea06b430085fb1b9e040c0f59749075e22b48e3419d8dbe27820bac0930122070c7048cd5242e05d46f44103812e02447278e0f02fa339a07ec06501fa06740e58a152636221408189e713b9067607e89250d52072c50a819d11f64c6c44387e503a21b144a941d1812202541ad916c83971ae40e589532432272435a819d11f617241ad8093012e1d5c2e589fd13ba4b0438a9072839706746d489dd20c6272447d85c7012e02440aa8fe50c0618441148a0707763792081c093012e2174081419d9ec6154450a8953124a06244ee819d10d2001c503822b26da154c4e4419d8126025c8768103a58227f207ec007140d022e15489950e79019e1ef8897020608441a1886510aa1cc409a80590cf219fc0d481052216022c12b911b224e161400081fd067a2f4c2ae95470ace2fe44b09237048a180c1d790f5106a0a1c0df81bb036a52140ce8d1f11c633846c086e901fa366c69f80670396074479a40679b020afc03383190f1e22fc3c1826303ee4aac6ca419d8cfe55a461a90bb1851040e0ce80070205067638c8f630aa604e411482f50e7e227c4359491113a415411e819d05f2318c65483fd07350be617a8f630aa604e4119822f0452225c01489770c060e6c3058c6a85eb3d8c11e873b2a562a8c0ce8ca3005206c664794ef195d03d638c83fd01ea15c2081c5530206460417a88a10e2206c45be8c7106ae385a0d8c10323020bd40d8889f10d60c0417c8a771c9205a45ac81bd16c90be65b78c6306ae1704add41b1a302227c43581030a8a067417c82f5042a17643a68e490b822e54784943118e20d740d8872c86031ac43598b5885f306748c08103071243d48a182f5113e1f7c10a8fd50e9a170c1378a3d145259d455142f59152202444f87df16ee2c4465782ed06ae582411586b32c6906762a991812406392410a8c8918d6292c65741038712040c0ce8c070e460bd41148235182a154c5f882f9042246041cd889d0c0e41541fe8c1a85f3040c17a8235033a06a217ac10310ca0844179c039106906761c4810300522ff40ce831510ca04d41088719222e303a0cec3890206225c1148235045e08cc60a89770c0606741a182110e320e6c2a98bf0833b040c1198897045e25dc3868c17071208d460a822900522ff439b831117a62fcc19e8bf9026a09144a693fb18364a7c5f89443181e141c37c4103833a0bcc108834310ca215408187312756294439e42f396762b7c8c0889f10d6))) (q (ReplayFast.packedGroup 6 0x16e00f839f08061004af6850d287500961cf948d004a0364201840100b608bc113405b80520104039888f1a5100961cf948d004a039c1b8952d032609e40204025873e009402d8315261e02a602e855307b1016e1a9839f112e016c09486c5006a08bc03ac075056d009644b827701d60e7ca46889704f20104039870f015238f401286331ac902a600e839f062a4c3c7818175213e15041ec83ff0ba212c2039c897026604ac9878d288083225c01a894d00b60c52016c0410062008401683a90efa4a2c39881ca8083499c088804101b2100c36e8400808304442c28073034a0c9c001889706ba058c1a1948d07c20dc475f84d309b2074420285ad0ca642cc3378ecb2e22172c90185530a0614ac86585fd008241440f989db03aa410c38e873f10a602a49f88751145507566538c0516da0d5c9f84111834a0dc403981a5064e52340f3811126c215f2088c1e70ad6058c9f185ff03aa04444af86f483cf058c200904701b2075600185ff041a173c2fc41a5a91a0694200840501ce198432989a6834b01cc1a181a503a30ffc0e5c0070d0106960d2840282c7490c9418163034b42cc2b786612a11058e28084cd112e3afa06ec90b0c1e08ea039d48d02c601cc3408405080603740d24073a91a19cc88580730809058e85986530cc257acbce958d03da15bc0b141c78b5207544ea41c38e92347a0dcc547141e06e41db8c6a8373396c5078cb483672bdc1dd8b00826704cc3c841af845e094c13d9420834f0d1c339808482ef1c148bd4175854a518a07dd38f0412000c1f784fd09de038e48c893f071d036eb7280b9000e091c06d8151192631d47ef8b8119664d044238841106243b4242817709be175ca558c1906ae038a06dd6e5000e091c2c288a301b603f407d80f481fb173c104938f1a6633446e784630a0246ca07dc0fd0b2a37ec07d40fd987230b45f38c5129a22d3a07dc5952126326207acc930b2a010a071c151192631d465980e30085036e6cb85951f7a036a05cc0071f6d02c60c3939a814f0d5c022409786b6011204ac6cd0d41024e45d887710f644e44629312812319d4108408f95162c1a025c04b113e03f2025c0fd009635bc07d40638d9a029a025c04b0162154c4da404b8162024442b8093012e4b0404a80b901f6018c025808f045e08cc969827d06ba4bec22e8035032223ac2cb92728173025c0498857258226e204ac0fb04fa15c419083148123215c049809701ea02e411481752582250404b809310ae4b0411487df00c6024404a8357052e0bb448941758fbe018c048809512720d5c14b82ed121903d63ef8063012203d40ba8939277a24320bac0f510ae1f7c0318093012e02449608175277a244a0bac0970126215c960894081eb215c049809713a24b044f840b18096018c38880b102ea17140d380f5049225141ab97f081eb025c049885725821f7c11480f51281069e04b809310ae05d4960804b047a27c20bac7df00962744124822901ea08f449c40f580c6024404a83572fd502c6234889d20aa20bc3ef806301220254358817501ea2574a8586cd016224e41ab829d04562432058c0fb00c60dd435f827d016103d6417817510ae012c358889d20aa228407d80630e222734b85835706b224e407a81c681f7069c2a980fb138603f444f882f035e05d44ec41af834e154c07d89c30d62025c048882f035e0ecc24385c113ed06be42b81af105e21ac0d3855301f6270c358809701224e844d690b1076e0f7c1e28abf11ed06be2a980fb1386024c04b850313ee17042dc40fb834e03ec02541a7834e001c50141a7809652b402581a707be024c04b8095035e19bc4df91810d5a227c34688570e02417c4f841af8096069c1ef866f263a1b0c049809710ae27c496089e713a1069e04b80950d1d018e03180fda302012a031c0631eee03f20bac09701221ac498b40fd913e44e442b804b01fa154c18e40fd8096024c04b8103095a03f44f892c11ade2742081d2cf2ac6124c1a0973f28c6098478182a50ec652c207ec0030096024c04b8095095a27c450192c10b761a3c4e889e3220a0f7a031c0071302018c46f85cf009623444c580fba3024b2c98d40b98492012a031c553032e012c09c89710452001c4c086b10e3246048368063113a181c496905507fa262a031c04b032e04e411489710e220254120404b817203ec07e890100c624b40258007020619cc4c083df03a2599ca51410381f603f4031892d01721acc0dc40fb81f6018c0258359012602440fd81031256553440087b3034e170c4a041038096018c07d81fb06b202e4049809106862e9c6ae93ab1272161449e85c7027a141429087b5034d03ee02581fb0206012c1ac8093012203ec0d385c3122503ee3db8807020603ec47f954d0095040e02583590126024404a82ed02ea040c14d874d034e1edc403919482eb07ec02541038fc620148ca40fb81f608a443280b881f702e4398804b06b2024404a83430cf219cc1ef80fb0d661814b34862881f7024404a891705da0a5c3f087e30f9e2014133974706f1012e02588d501fa237c03188d90172024433c867311de0f7c30285da80c7001c03181c301f627c407e897d06b21afc41a90610b9626e40d989cc81f7018c0e18093012e024408181cb035e0d6407d88350b962744283817481f7) (q (ReplayFast.packedGroup 6 0x1d8441a81b51489012e025886080b7012c758403780961e5a016c04b0ecd007651187032c12284a00cc03b0082007401f80190686004401b8553000e010c0a8802d027100de008801d047a010c00c83430d8a010441a85532de216f401c8229006d007601d8041002200641a18c51003a154c0039203185a311c1398043239630e200ec019068600440208c51169e1abc03b800317ce0bb400e8a750ec220043ff886b22724154bde9313008619bc033401d80320d0c0088041003900ee0088019068601dc001803b0cde010c02d806f17ce01cc5a782ed06ae5ef4115887310121f4c3b0837f04da29d40be876a80e7000c00c8343002201bc5f3803b0cde010c02d86ab0e2600a461c8f6314ea0d640fd813d0b8e1d92037c011007619bc021805b0c0e1aac0208077000601bc039883529b208a401c4073a9b208ac5978b43263205440838a3080df225c39b850d00522afc06095ed26b60c546ce805f8cc6065202dc011007600641a1866f0086225c0208c5100b6478461b405b86fa154c615404180760104001861709aa3b2c9ec855301de5912020c0190d7200ec39a8617298a0eb4020870f01c20d3c09889e70a2d010630b8e8e8077016c00cc30f2ece006401d912726d60d3201dc0190436225c02087350caa1c3c3c896170022006410d88970e6a195438787910452010401d805f06ba0eb4188813500de19bc021406f82fe01bc1398c510e463b3a037c17f0e3a00fcb598c370e82311202fc7350676006410d809a8083006439b8041061e0c440a381050436225c89386551215010639b801900760c44020942b00520c3c34082330caa3e72020c3110032225c020830f00b2086c06e91268083225c18880192612057418780591e2247f200cc3110032010439b889717a600ecc0a97b70182052c4a186808033010439b8897067a2f4c00c803b061e0c440a38f110d0248dc3d6856f1a3a5bc2020c03b03960294ac6401980760c44a15830f00b21a0411787352b1a0ce4093889703da00d44ac96a7003100ee9d587310622270401d830f045e19cc60b403b8cf2225c398830f0622198c772805912c247f438687310ce61d2c0458df4806f004400180b7006e366401d835929b629ca01dd4db17c900de5f38a751be63142016c01100861c4c23e80030c5608a403b802d1b32320a016c0111419007677f80431ec6154c4ed80da802300dc677802d00760c3493380370686007400880070aa61a0439a804113ce5bc43ab85ad134204e447993810bca17cca7a8a3b006a0c7c029805f05721bac037870d0caa1c24985406f8e6a551c336827f064a2c8a02fc03b005a0d0c003868100825bc447985530006017c30b8ecb01de117a02fc02d00760c3402096f113ce0932020c02d0686004401d830d000e1a042a980370dca1b1435c95e5008204e496e84570b5a5a9c07f4041803a0044933802d068600ec18686ef10361ae436286e5000e1a0439a855305a604d401b85850082587c336806f0c06097c58c8b0721762bf2020c52b029605143e5403b80220074933802d006e00ec7b4805f0686279c3ab85ad0be6010432895470a9101060088037007600b418a87570bca0d0c4f385ad29ea017cb5396f10aa6001c7b486f5008208cc1494041800649348a0845f133a123c865403b80be00b418a9267006e00740088755000e1b9491f86c511a21bbcaf287eb1036298c0798041065645247ba97ab143622ac01d85ed0a9100ee16081d900760c7c3ac816d011d010618a8011003a499c02f80070eaa00b41a186e5247e1bbc362866311a200dc02080030cda1c34c4785ad010e160c039832721dd023e7e0865f1b5e370c6bf847b0c91021e2f691a30a9101ce2fe85830f8e0c9c05982e480bf00b402dc343039501063858737311e16b201bd267003a004413a86ed005a00741a1801104ea010402d80371b56017c67f908702f2350a02fc30d1aaa1bb4b7880070de6279c09c8769157203d475c822b022900de02d8041003a004413a802d068600dc18686ed2de21bcc4f381390ed2023c75c807d0b2a3fc47234037862a007478a805b0082004413a802d068648fc37690850bea173c7fc803700be376ca82828a806f0074751803680b7007400884f704e9010600e801104ea13dc016801d0686004413a804100b63c5418a8007247e1ea42fa85cf1ff201f46da8d4519ca34040cf805e80b7016c13a4041803a004413a802d0686010402dc30d09ee001c91f86ed13ce00e41234041881e104418a802d003a004413a9083247e1bb484285f51b8e37143ac87f7064e047a01bc01d0022148c7b08f6b310e10347b7402d803a0044737847719de347a00ec01d0cde00740168735235e016c020803680b71b0caef83148083007401683150a721d5a01bcd73062900b639a91af01510076003801c804b5abc18a401d8d020d0c043911b01c9004601680250022187c02d82830d4d00460128897073e5234020801d2efa01cc6bb95871d9200dc008923a80e75df400e839f0c2e18447fb85412f7e4f02012c39f291a009403980411b3a57a4098812903221c3c18a8637133901ce012839f291a007c02d80d909a61334088870f00e610149ed83db02263bfc1264111805e007c44b861b1286087c432868080e7007c3379255247214b436196f11b75) (ReplayFast.packedGroup 6 0x2a6c1ac8a211819050e3a79181113a415444f91390d0608f411893131fb61f0c03341318e321cfc44f886b292208a4ae086ab026204e496e81b32d6a050c7b18b608287165c3b54131a1ea1a0c07481310e321cfc44f889d20aa44e4989919082631a0c3ce87190e7e227c4359491045203a40cb813900721b0c27a823f0d9e04ae33a806682530d0400c87570592055c1ae836d23ae1e84ba1411f9cca29f2088cdeb0cd61acc5aa402f805e0a0ca9491ac820f0c6408d873b06920bea07fc21d027103d689295b5150635ac637835903f64f8205bc4b708d60e5cc00402780ee01d4362828706a60d34bf9889706ea1d5c0018303004e0da420587a1056a19d4a6f81b70aa655445f782af254603b4a06978d23c61a0c1628155147e1a1434b843b08625eac2f2809f096e13a441c88251e7e016e51f8213054e016c15e82bf1f29027e81a84e9107a1fb417b82bd057e3e5a03bc55300ea08d458c97f3112e01dc001834d06d219d410887a129be1b34114835d15a901de03a80770d8a0d3416a8b05056a154cb78955080ef0d341ae92cf00ed01d636283532fe601d418a40778452027c11a80771631027eaeb97f315c600644938ac1013e2c74003855316322bec5d683f303e60ecc5b58eb4813f1ae404bc0072de23f5203bcae30032249c119822f012e2c7426a82110c0a154c481807715fa2c1cb7286b107763aaa04bcae30032249c2a98903013e01de1ba8a8906ae3d8c560404383c2241201bc83f006d000605b8673016e000404b87570b964eac0bf81070032000c0218be314e22e8403b8c34812f000c00c80b7120a1cbc2d181070002418407a80971b161c3428982210d3e4f8c2bd8299229a0d3a07ac019016e241439785a3020e000407a85130a2a03fc1ae834f0eae0a64b7380e70ce6100a07fc0f50e1a02dc48280010006006439785a3020e279c3ab80ff061a3e740298110822b08ac62c4111849a096c09740ff8006006405b89050b46499c6c5816f119e1a1207ac0b7120a025e0018019016e1cbc2d1870f1b1615f483d80711c9901de0fd93b127de5532037c7130d662c7a021c003020e006404b887700ee01bc45d8043148a0d645c3406f812e200400c810701fe2e8c53991ef17c9010e05b86790086025c460807710ee006407a86cf2a4e22ec998835d00dd025e89c8019020e03fc04b8001016e19e4021860502221d3c08a86cf0d125c4c13782d4822b29cc1ac8be4822302dc33c80430e2603fc04b80f51106418c2a6410780025bc207fc097000600640634097816e19e403b80f50086025c053801916420d7c38980010aa6153c5a084512de228c204bc00301fe010c59780f5000201dc04b96f114a903fe33c80b681eb16f43ab8001816e1d5433c90f30d72010c07a80a900ee03fc0838001173230ac0788c28820f01dc05b80a901ea19e4021871300061aa407f810717c65b3c5d0410781fe01dc05b80a90cf2010c0018107014e2e1a07fc077016e02a407a86c50d721aa45908b4b01262d32000c07701fe1b143aa80b721e619e42e285c902220454121810700022d0c4158904820f01dc05b867900861ae40018991020e2f9208ac0f5016e30d44cf8a70822302dc0548b9b133e2912083c077016e02a407a86790086000c5c380f117c503fe05b8003015207a207ac673016d03ce01f815081d3000c00c811a816f00640748a6b000e03a435c8019016d03a600c800700062f9c07a80f30d8a010c90185532de2031c074824714ea02e41ac8d1681eb03cc00380430c0e181462884d5042103ce5d2800700861c4c5a786b300062f9c1af8c470aa601dc61685c1163d03a64f38bb8804f0d9c01340b7816e010a072c5c31105038633d80190cf23ddc19140dd81c2328c06e823d042250ac0eb866681c3037407080e50d5632a403380c681cb019c06e86c501ca5bc454a40e581ba03846038c9d01ca32a438983590b861fbc43785532406318cbe58c8081cb037407080c681bb03745b7800719461acc0708c0701522c2c5e0822b03920d7c01e88010a861b34137886b16de038460382ed000e328c11586b306ae0a7cbde862918c628dc65440dd84222dbc81c8b0b01c2301c0e480dc81c3019410880071946019c25640dd80ce2f02054c67f003102360468c01018202a411482f2815302346009181113e21ac0038bfb01522ff4060860501c218a2046cad701821b140038bfb01522ff433f8bdb00fa02342d1872f00fe00645c5824301c21f3411480e501ba00cc1cf906304b21c7c6b440e58032438418a8d7302a609d43ab923d03450386358906317d1037620192832c06504407480e70dea3e042ff408d95ae19fc00380a917fa06a406f808d1715030600380c118022ccc5fd80a917fa2b5c11594a310d221cc3fe87d301ba2f6c00c8b8b0486193c394949f04ce2fdc1f0841705ce154c0f485a307aa358206ec007018219fc60040c197f62ccc35980a917fa342c56b40418cea1ae402080b7ade2048a054c6731802001c5fd8675014b00643ce85510245026e33a8018811f19ec00c408b835e04ca01dc6750075021e28693971d3200a40a1895680e74dac16c8f750cb61b14181973b29be44bc0ef8ea680df08ac1148b21062a000c5c38721069a0d3c969826f17461b3c9e88881110e21e44048a3504be)))) (q (q (ReplayFast.packedGroup 6 0xfcc000400d803a0034646818900d60034646801d02924b7402480430ba65afc650872319662c545bd8c6f182601441a6835d2c1220043ff886b20aa5b743af97510001014600e800d191a4b7403580b2801b01246598b1500d62dec115804318de1ac438985c5001a304cb569636801b0124659804318de0eec58a806b16f608ac02880491966010c00e8c6f077617144ff8871109200341638ca080ff0d041c483670e6a0412035cf63003901a600c80de80a3010c637804919661ac431740499dfe0072008c00100060044b444043a1ea007201bc3bb0c5a066a016c6cf04210076016867f003900b6024801d006e00b47c78a5920c602ba01bc049012632cc35586b119724864637402d80922c54550809319660074034806b00a22dec17482ef0086028c58a822b13f2102c0168c8d077604f49d7848901a621c438087b71bca06ac25b81f5006e13a2016c0a3162a08ac4fc89ff081646e41f98d6f03e60ecc8e78cb9275e1224592820f10e212dc22687b709d206ac41d813b026e00b2028c06b05ce418c024801d00fe304c33a821109f61b1437a86cd162a024c659805118dd01ae024807f18262c540498cb3003a022c8318c6f0d8a13ec18194df0cea1b34108805180a232e43bc806b1799014633a821109f6537c3668b151ade08b46468341077601445e6408b8092024c6598b1516f608ac3898069011501fe0248b15012632cc3898aa1003a01a403f8b7b0d6608ac1768c5918de02bc52c808ba0ce09bc7ea407f8092024c6598713154201a40fd807f10062204461954d06f62f341ae92d319721aac989876d042216f47c7808b14b101fe9018049108a21b455080931966323409e82a30087154c637401d8092000400c8003003a2a8458a8c1318e601f40fd8e6f019a350200ec0430006006400080930232007454d8bc7181a321c0fd807d0b2a04f40c296532a990076021811900060064000809300fa007452e808d171e0ee42ca813d024a5d346088847109621bc3d396e103022cdc0ac90630d7e300c1ea85a300fe36aa00ec0010086046403e8019003a29348e98bb303f60ee42ca8dca803b010c08c800300020d7c07481fb150e0ee42ca81430b7a401c8488703003a0bb40808422828701a45e188190d622a7c90c8a7a81d30d7c0008043023201a41bd880110d603a454385951a265b8453d9063147103a6034835f06f6202481485d7008600040a185850b2a03a40ce957d18a903a6abe80e8828701a41af837b10061e8c81485d70002010c08c807d000606140c1813d02b231f40a185bd01d244fc2d1917309f2368c90e85fa82870004021811900fa01a41af837b10061e8c0c2813d101206742a98c548233000c00c8001012628945878adb1602288c56581fb0772165409e96392a99010e04981190032037c6a78043272d046633980030002446c73785cb0b520b8491f82188127038404940e9a00e31542e48a868127012433c8b7b162a19ec000801900062f3460981c905da200c3e7866f0b6a01f4135408b803213cc36584af0e6a169c0ed8e6d223e0f1c129808b0f32484a024c71900d2024c09191810032288444e88a920aa202402480e90d7e4b4c77483fd06ba0dc41b7831523ae08a4366839b112e1e84887855317d903a604981232302227c435801901d204643a68a0f02550466049862300d233ec2a9811081d3012404981232302227c4218a2100d208a4b238139062a04d469580e919f605a4312895b16c103a6511822b0e0501260498123230222a4404889f227221ac00c840b1442188c38c806901d23f5413781192b82524420492c30452012423783150986368428c87c882332de454f8b1303423042074c0930246460444e9055113e44e451080e900ce046454f8c110d8a279c2a98c8b0a8e372208cc6ab262503a6049809b0245024e3888069012603a454d8cb12302227cbe9855318d103a6049867b01d1024e04980190006001c0838bc6812719ec0348a9b161e024c6069181115220243b081fb05da4164b368b7481271ae4587806914421d5c33a8bc70b7a32bcab8824319f6227482a806324320442031c27d07fa018c248406982a601a40ae835b06b2050c6598c0d16ea024c969827d06ba04648eb40938286054c587874f196205741ac8c0d14422f1c04990cf195d050e0a1806902ba0d64609835b16f6058c0b6c27d004d058e0a18069197205741ac8c1314422f3458a874f0006024c048414382ba0d640a9812302c60c3c17d8a7f028630420b1c1232302227482a815d06b20d6c3a78341166e029c0988c1082bb01a40a98a9b1542048c0ae8a2114b905761ab8a3900d22a840a98a9b2302227482a874f014e04c454f40a78e3209f41fe96c700e901a6339806900ca2a741ac8c0e80d301940ae81530ea21d3c0348a5d1536029c51c80a9149a024c0638a9e80d301940ae874f06b201a40548b8f0126031c608415d95b60d64512415382a6057451c83571eee29720a9c15d06b60d647bb8b3680d31cec339806902a505760ae823d046a50ac1258a9f19720d641a38c1082bb05740b183590cf23ddc609416382ba19e4550406986b60d645bd8abb166e01a40d38243164d0576341874f01d21c6411e873f113e227489c9055262619c40a9cb7706b62a720a1d181113e21ac11494910286) (q (ReplayFast.packedGroup 6 0x173c649855717a1022600b8c190006329c8318f63001a364c7c78087197e02247ef95bd0121021e96981cf25f5005e00b8aa70b9e20d40438b81002e2a9c58c800d06ea0c5411480a30126459c0548ca71b2650e45e880190d6e3f5c05381212af5028e00685c10aa631d2043cb8106ae005c553800d026a052464985bf0a0e01cc6ba858b010e329a049c35700e658da044c5531f6d01ce2a990b4802f065c0058073032e0dd404485d71b26154c05c82fb018e005c2d080188113154c006807303f60d649018c930a0e170c05c809325f60dec0c392ee80e7065c0399203001501ce0fd800d0b860d640cb9167236a002c2a98092809b000c2d0816d106a1b1418184fb014a1bd433a85ff09ba1e1a00bc15525a64bec8f1909c8017154c7ea8aa7170231d416680a3002e0c540058663043a04f46d98d6f1925005e5c08aa718ea028c166800d06b604d40578c93217241dc7508f910112013406680171faa117c05f80e700e5033619f881681133a8434190b91f2241dc09a82cd1faa00340a68d89024e0d3c05f80172136452c04480ed021e102c22387af047205cc7278e47016e394a05fc45f0d3a3d1c1c080ee802f170c765868109f61ebc00b826502e253fc79140af97022a9c63a80a3059a3f5458c814b28c6172c4f388d120323f7c6d080331eea11943778d591c3d01ce4ce834e805b30642e78a09001a23442a98cbf18ea021cab18367259e364cb38818704de01cc91995090059021e00680a90b9e282441a855311a22e0463a8cbf1fbe170405f8c19015e0d5c0c395a1184657ec42e82110a0e16dc64985d7010e225205fc5cf11a2154c41a80fd204e166c06d40afade21b1405788f501aa08049e440af98ea173cb7888d1197e003460c86c517020d5c0548c2300760842054ce6722cd029e63a85c11832151439185d922fe1d7c0c388c11192215c4048f5b25f62c64b048b80814b1b142f490870be60184a6f40938b860d74969834f069a32fc7ef80b9030e09bc37b408b800600641a440858a6235ca041c00306220974b5240818b8616fcae3406f84ea112400040218b56000401090470385012e020804b008201bc33980dc80df2b641218643063201043338084809702a45c6404198161cec037804b180a010404693a92302227c68990f517d5010602580411809012e77f806e808301bc311804b25ba1adc114918117d6227c35880412b220372020c86b29220104604404b8032012a020c6730082302a037ca5b00de023403fc71900fb53bc006406f80de01ae00c806a80df296c35b813917d601bc091867b180901be8c088a104521c444bd871901322cd411e822f02663014358959107360374301932c805701f401f84350b0a523c0af867b0cea00ac03780d70216043470987551e9501f601f858527b2020c03e819900de034406b80d90102042c4bb807f1cba04e203fc30d125208bc10e92a91fa901f601f87372a060364037d14b244a0c52035c0070097029400e403d949e07ec08391811152202438c8a4f17220d64566811b25c64654b368b28803b000c00085990e761d0c45287d10692046c00e8b91159a01f401e8b292cda49cc7b18a4e807b0bb4bda826c803b000c08d8551020d00360068679009600f4606807f00020074035808d0b2a1daa035c08b00fe003408e801c809701fc00140499a3e000201ec06f001a19e4045804b06ea2c3c5e38caf007a012403c8cb0807b012c6578b0f01162f1c1218375003a2dd4b2e803d039213fc401880911a21fd487a85bd21ae044437d875280970034054804b001a00740538375052a2f2c87a88350e562ea45d9806b0125029e00e804b001a1c4c0458acb164e0d5c359822b2c6e16f48798ac30cfe267a049c6731791022e054800c80ff19fc006406b877616f4367816512d23774114826f03de0d4a025c06b009501be339800c8097003402585bd00de234455d807f16f101be025806f039208ac400886b0b7a003446886730aa600340dc867f000101be025800d0aa63b440e98b00809700341af87250e26007404583570d6601bc028916b2b9e1db445e891103e607fc0fc85d70586211426485cf12c64d7c2fd804b15ee00042d496131601022e00e8abb0b9e23445bc800d00ff19cc03c8b7680a31c4c4e54049852a0072006c00d00920144045811a80a3014403f8131001901fe028807f0d5e0a1c006918111522024024801d2de21b043618c0d2cba006467d8b0f215646540f991b880ff01ac028800d2302227482a889f227221ac00e96f10aa61aa43608b5526262dd4be58b77157e2d82028c07f00a20034024801d011630446458b792de20d5c35486c31f0633ea045c551003901fe028801d0ba601fc468800d2302227c435801d02a22de401f86b314ed01fe00e85d31dfe23446584051803a01442e98019079602fa028c5530116003400e8051196201fc6b6864480a3006433a800d011601448c0889d20aa227c43580a700ce31b44318c8a80a3003402886cd23ae0d7403f92d30a8d01fe9698cb080a3007402886451961014600e86450a8d01260068049095a124c03f973c80930124028408b847a0032028c00d003a082402894f32e760d748eb90cf09fd014600e85cf11a200340018189204e13ec01f94ab21ea175c18e911300aa55ea021c3b3076e) (ReplayFast.packedGroup 6 0x31ea00fc01b000e002c58e8b850fb63b7c03987130eda21144368c99155a08ac001802301920d8c01b8cad18f616842e6820509e60794840401d963a006e00d85510039006e2a9802b009e007c11e801d0d7204e48c088a510f601ac053801b2406225c03392d304fa055417d82170e360ca41b78371064e1c343019207202600f477d801d00d600ac8c088a510f6154c35c804f112e029c033827d0e3608f417d92d306520dbc1b8832702aa1c343019203003e085c9038139202600f497d818706ba006c00684fb103a227c42b889d00724b042258df90d4500f62d0802d0afe563c3504039829e31fa019c67b1dc900b61fb80328057013400d802b020e00f4016402b809e4dec01c802b00aa55c444e9055003a013c00d807d149e090c031407d809e01540158719001a01f41219571113a4154031801c80fb006ca778bb480ab013c00e86bf014e1c6400d8aa313ce06c2027c06b003a486409c80418d72025c6b78054807f518c1408695009e1e843e0401f891608cc09c401d809a01ac020803f003a007c00d86b72c923fa467d4041807e007400f801b156201ac35b8222807f007c00d803f00d6460444f889d227241540208aa52626374a020c01b003e0074020871900fa46a2020c01f007e006c4f98cfa807f007400f90a300fe419201cc06b04aa030c35b830d0271007600d801d2406324400f8aa50e323e8200ed181113e007c41a90630b7a00e4006801d042a010401f806b003a1cdc41a80390d8a007c27d8675103a3bbc68d835d06e2475cb7386cd290a263201fc01b007e2a4a020c835014a5bfa00ec8350036007408d84fb014a537c6b6973a807f006c39d871100823b0c630401f80361cec87a9181001a007c00e811b09f6409c7df94ab2156175c10a913d18fd007e2e7883521ea020444b800d2302227482a801b0e7601ac043866301660d34aeb835d003e444401f85d70bb2059c0f981d4810f003438c96f10d52006c96e8315215604d467d911724450206081831c809b19ec035402b8056001c00d8add0e32013451385cf11a243d441a8aa915f22af41ab91010b820032026c01b0e322b741ac81fb23024b8c44f88a911420d74404834d06fe0b9c2a9819700361c4409c8af91e065f4c04c8b170ff62af2015c01b000e1c640158a27009a172c03e8b02809b001c00d802b144e01ac4688b172302227c450804d106a2af2026c6af009900ae00d800700d613ec39d8f630312409ca55802b05a22c0c58485d7159a141469d404d80361c441ad80992f262be435b8b0280370134901801a809b006c1789181113e21ac0488229009a1ac4507812b00d50136040804d0146006c0359181113e21ac048822929221b142a98c5b09f6234400685bd010e4b4c13e8c5306ba16843ea809523ad013604880a32302227c4358229009a006c035949110ae154c311807f150223442de800d02aa4b4c97d8087227a073417d870d23c629e42eb811681473d8c00d409185e6006a040c553063a006c181937b0d8a5cfcbc68757037604a2015c06b2e7a5cfc1a084fb2ed6198c01585d71e120d7485b83368037006c16b84ac80570d04a5591bd3029007e2e784fb0b4240940f288d28037007c3118711003602040068091023643d48c09649113e22844358a7700565c2c62d8b512f7a2bd2048c5510035020600d85cf11a203ca00dc1232302227c435862300361cdc0408d4f14ee46bc44b8f17155102060069181113e210c00f86230e22154c04088830d62047c55791651e45006e048862300d6006c7ea86b701fd02468c0889f10d6154c09c822901221acc50780a3011a05a477980a78cea01aa051c1390452460444f886b0c5e283c00f87110772220c00086751de502468c0889f003e188c9788b930122344c51989af16a5024655795dc805f142c2aa910d05ba412a015c5bf19f5007e8c0889f10d601ac00f87510e9e225c01589d3037a07142cb8a570766028c8a18091014e0c541149491240a00bc35e89ab05960d52053c89f1086029a051c74f2302227c00f89d31086564411480a8812302448c0889f003e274c2cb884310d61cd405180a9862a029e09a8d090019028e3a786230452198c77286290c06454a015c02b062a02443a7822900d6564409540338b423aea015c8970122007c0a3814101460c34015803501524684194803312ee01c430e8d7a8067024405180a90652050400f8147112e460444f88430ea21cec0198151042e4294053800c8153007c09a9181113e210c03587510e760d3c0da81ad001a40940198d09014f02341ab821516bd00ce8df90da8057225c03586230066033c053834f069a0c2c0c790f51eea1e840a8802b1f2200fc112838c814f033c019889700d6188c1b8832505be054487a802b0b0a00fc3d08f9100de0fdc72e40a3828e02443a78623061e08a411d821f0436518cac880c500ce0d7439a95ed109a56342b7905a8123188c39d879d06920c3c18897cd1dca016411d821f0155007e38c806b0c46169c00f801b80d6169c35b81db00364e7411d8138803f01ac35b874f0c46007c39f889f10d6063409c94631fa901363588bae805b048c0838b90802f161c000400b805a005c60c8a09058e00b400b8c19009a002a044c35d2a025f6a016cd93001a022465380171832002c1048189005a))) (q (ReplayFast.packedGroup 6 0x355a00fc00300ca029401081352e7e0264004835d0b4203540ac8585001a176402e40098012007c001813506220e0c1444009801200b409a80a50006019401082030416007cb9f8315069e489494d857b073a40ac21783f70bf2173495280d108be1f02004c02d026a0294001806500420c441c3820b2e7e026401c80d50012056418a926b244a19d408082431dc605ec688402d803e0a24001401f805a17a40018065014a005401f838f05ce00842e680d1007200dc003801f0016459c7c28096807f02940018065004200b43aa813501ae00fc032801f131a226433a940d00820c52016c02d03e20d742eb800300ca029401081352e7e026406b831106d20e0c7a585850b4203540ac805d82ee439a01fc381062100b63ab802d002a04d41c78203062a0d3c1a682a50c76017a016c00300ca029400a81352e7e008406b8315069e0d348b482ab1aae4a6c90c80d12be200fa010c135062a000c0328021002a04f4059973f007a030c003804100160074078802c807f1aec0ba805d007d00860328022802b042400381352dbe08240538015072245e49c78d330b0a0084056889921e21dac0054021826a5b7c7b182090b9e07040538553017a03642c281eb000e1dac00585a30bc5005617f82090b9e07044098d330b0a4e3c2318307000e3d8cb6f8553002a4d9405e876b0042002a053c2090b9e04242fe40a5812604d49cb80a500063f5c2d391b920ea5d3c1058511309a423419640a5826a000c8dc90752e9e0e0ca5f834e8143112c76581008003163c000409f8b4e076a042c3a30109024e03281888123171437c408981ca415a03dcdcf0a02038a03bc5c11d4901d62a980fa80c308ac03e405b804e4b4a029c3b7000100c62838e78805b19d408040278d8a001c8318835001600b4030898d0cea1b34013826f04fa007467a8229184a5bc418a8e130da9009e016805300c219d408086c5131a1b3427d840b2de220d4003800b2406418c013835d050e3c4c15a82b301b203b405092a3045248041a983212b6e061ca828031240e117c03b8e130d061a141628a3f0b0a17946e685a12f56016c05b809f159203d2030c02d00a61b14b78920320c6001c07780611e2644bc1a9905126fa1a02030c02d00a61b14b78883502ae001c005826f04fa0074343956f1bb9014e01686c5000e002c90196f120c6008c0738fc504de09f402984fb01de007407d92b110d221d496180f900f603f2029c01d00161bd436687871bba19d4077402d805a0dc41828023013a5a22016c30505ce1b1400696f1106a055c83180fb000e002c901835d00460dcc44b80eb003219d408080530c0a32ec13e8fe5096a4bec90386a3045248940c3844b005a03a42dc885910be21b440486290e9e1ac41bc80c480a71b14b78883502ae008c1b9835d003a006433a8101000e002c17586cf0e4208a46f6826f00e9009e011802703c60bf47c0402f8dea136c03740278d8a20d484385e90be6018437a40238006007e013801f04fa007200fc55306061b144c686750d061b34a068f77001620d4013826f19ea08a418a8ed700a606fc05d401d803a480c011401d812200bc2c2808900461adc00f80ab003200740538a432871022604480af01260242017c089015e024401780938192172400f80ab06ae001c005819d0fca461c00e402f805e022400f815a805f0224057801f0156024401180070b4e166c00580a503f600bc0648d2f1002465400e402f800e002c389800101ba0224057801f015602441ab8469001a1c8c2e180e50bb22224a8f884f239243b41b0802e811300340118eff00161c4c06e801f015602441ab90f50192170444490ed1cce02240524023801a008c049800701b9024e00f80ab004602441ab80a90b7e1c5400e96370456001c00540238046154c05c4023815216fc38a801f01563d8c05780df0ea61ee4011835d03f646d2011c0af003e02ac1a78187004604fa044c5d90112547a00dc01b012501ce00d80728017006c0054077803601da013c01b004d02e600d80b88207006c74f40478036011a011c01b004503e600d80f88203006c10840ff80362a2207ec01b1fa103ee00d8f8e81e7006c4a840ef8036091a074c01b2b69037e00d89b081bb006c40f40db803642d206bc01b13bd035600d8c8481a7006c5e240d180363172067c01b16b9033600d8c668193006c63d40c580362fd2061c01b145902fe00d8a828167006c52040af80362ab2055c01b183d02a600d8c98814f006c5eb40a5803632b2051c01b172d026600d8bba812f006c5b4409580362cfa048c01b1709021e00d89548103006c596407f8036299203ec01b15f901ae00d8b7280cf006c586406380362b0202ac01b15c5013e00d8ad0809b006c54c403d8036294a01cc01b160d00de00d8a8e803f006c00f8037046a002c11782330452000c0068a171ec6418c05c890318f63264283802301a500de7bb801b001a000c50b8315003e3d8c1de8d251932141c01b80b918f61704b9e8bd7102e04d400583bb0336211c420886f2912084401c801b0bae17641f38cac807343b482a96c921f500de831801f8036001c005801f0412173c0a880fb07d100ae00184fb0b96169c4f391b907e63f540f2823702423f0c187401f80362ab458e8b85000e002c11587130006007c35b8fd51dda) (q (ReplayFast.packedGroup 6 0x1c3c2948f9c800f000c00c8d8b0002001c034874700e2004c93386790ce65be4004800b0eaa1bb4006400b8002002c003874700d2004c33c80710ce65be40049267002215ec842806e8023000433980030032100c9f1928301b2027437a400b8002001c3a3806900e219cc0018019062a002c41a8d830af64a0c097400b80020c54003874700d2004c33c80710ce65be40049267001648fc006c02d227d002e00180190eaa360c2bd8403250600ba004c08505220c52003c30f0622001c004800b0b96579c41a96bc801735940898f5317b900269338271000200640e38082800b14dc1484001800e000400f8011001a002c389800900ea03cc00a835d000a142c2ec95012759001600b801f001203cc0058713002201d43a987e50aa60014009806b008e4ef40334015803e002407980750022003400b855300161c4c00280132a3e005403540118aa6002400880da802f00240088001001202540058553018a1ac4002871300ea01fc07980550086009200ac0db00ea002c3898b1f018601d400581fb00a100260028093003e0052002c005000e005c011801b20ed001600b80230682007404b80390132001c004800b0456009c06a8159003628642a982cd0206001200ec027002e000c33a80070016005c00483410046040400e8081009e034ca518871109200849c2401d80460404003800b001200a4033806b294603c4438801d1092003490c816b07760332014c009001a162c59e84e0804f005c0118028802f00442a98016804316fc00640178042009c00d807501e6001c00591670062005c062809500fe0eec012c22b008a093c0508024802f008400d80f300ea001c8b387ef10de22bc4248027001600c401580cf07765224080802900d6062c33a80168063034404b808d022a00da013c01b018600e4010805500c60d5c014836300cd00862a9801f000e036a00fc023002300342a98027069a09bc00f818701c2002c02d801d0c0e3d8c03a801100760d6405f80f7110a2174b3d960b006900460138011069a09bc00f818701c2002c02d801d0066002c38986ab1ec601d405f80890041004602d801d01c2154c008803080671aac03b4031804e0d34137800b1ec601d428f86cf020219d490180ef212500462a98027069a09bc00f818701c2002c02d801d0c0e3d8c03a80ff006600ec1ac835f00f202fc8bf8101240620d422780312d4e00441348465201d00ee03a80c501ee221442e967b2c1600c4009808c806b00c40098036806700f41ac80a28063012c1ac804c802300c41ac8011011900c601b83bb017d00a600d8028805708acb1b4029805600a43378675298a006400186d88053040403a8013000e154c039800b22ce00343028029026a002418a80f30452232a014c07500621fbc43780290072011404b40298c0a00a2018c6050062141c09680cf06b602fa018c03706b6025a015c02b061e022c33a803080570074018866f001600ac07980750452549a018c02b002603cc0808007003a01d48b380dd0fde02d4444402b8026000c33d8ac7062a268415d4029893618a403080ce804b015c00e4013a40600ac1148013000e002c0148025000631cca18807501e6549c3408a1d003900ae01280290026032a014c67b0cea004c2ce90f9055a00a401580f28053004c2ce90f900ea002c08086050d6e0ab406d8d170766353a009c67f0ce6167c012872f006609442868013073e00c491340138b3e0194012872f006609449eb8145029643f428695f3223a1d5488d830d251622e40098029005f49340174033806a19cc01940358b3e4c1c33c872f004a143415684292d5e01b2019c59f290e4c1c33c872f004a0582018c0e70f8a5be2014ca4917be00d2012c08f0e6e00a42868025029600c491b973d001600a400c8ff30a1a1cdc012814b006203cc389850d00521cdc01280191fe6052c0a2803100ea1adc06d888920aa21d444b87cb048a0404989801c806348dc43240258e6e00a42868019004a4632016c56b0ab201ba00dceff000343d42a8800080230eec0624001801a002c7b181510b0a007400086b30e260a3444b8011018a0d5c03e822b2c6e16fc0688e67138e0524a18809f12ce4b7406696d10692086c1d987230bb21c2c70e8e5b06ba1dd2008cf63001605442c2828d002200742e0800b1ec6000400d844f0b82181c2e7802d1cce0154060822b0a0e0eec018809101623792016c44f0b821acc38983572b42308c3b694d3106604044369391051e121c33a80528037002c38980011ec6012c00d80668023007422785c10016181ca90885b10fa03dc13781dc80033d8c0008553019d00067b180330202001c005876b002201ac33a8000802300440068187000e002c2e788d1003a00b47b18e67012e00ecb4d80308023173c4688f6321960042019cf63006602042e796f111a2001c354801d00161dac2c2801909f617e42eb95bd089e0032019c6431ec6018c016831905c500b62e783ef04125bc47b180870d82234400581510b0a01ec69940218136040200dc22b0035004633a8010803f009c1a74015800619ec0154009805a04d4052800300ca008400a973f013200242d080d502b2007c50285f30eae17dc18a834d043a0a945ab80070aa62344019823b30060344a5d87ae805b007c0018135071e0c541a682a10082) (ReplayFast.packedGroup 2 0x219fc00086730002499c0038749061e000c2e780050c761d5a002c001000e1d2418783110e8a001441a923f1dca01249d58404800700040038749061e0c4402c874500060064004800b0e1e48dc063883521ba14d4007400b8e1a14ac7ce400980021d24187831100b21d1431d86350eae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42831 : (runProg 6 (evenMask 217) (s42831,get4 s42831 0) p42831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h84 h90 h93 h94 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7749 u28 28),(R u1 Z3 1)⟩,⟨(R u112 Z788 112),Z4675,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨(R (R u112 Z2506 112) u128 128),Z6921,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨Z180,Z3805,Z180,Z180⟩,⟨(R u93 Z1064 93),Z5008,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1942,Z5756,Z1942,Z1942⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7077,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4139 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5149 u84 84) u109 109),Z1222,Z1222⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6741,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4447,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1637,Z5301,Z1637,Z1637⟩,⟨Z2240,(R Z6829 u28 28),Z2240,Z2240⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3658,Z7800,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4910 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),Z5653,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2556,Z6967,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1103,(R Z5034 u109 109),Z1103,Z1103⟩,⟨Z1965,(R Z5794 u109 109),Z1965,Z1965⟩,⟨(R Z2767 u125 125),Z7147,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z5210,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,Z6759,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7299,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z667,(R Z4482 u109 109),Z667,Z667⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2273 112),Z6851,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7829,(R u1 Z40 1)⟩,⟨Z921,Z4935,Z921,Z921⟩,⟨(R u116 Z1861 116),Z5678,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2611 u122 122),(R Z6997 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5071 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7194,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4223 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),Z5247,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2187 u122 122),(R Z6783 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7407,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4535,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,Z5476,Z1740,Z1740⟩,⟨(R u62 Z2356 62),Z6875,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨Z973,Z4986,Z973,Z973⟩,⟨Z1920,Z5719,Z1920,Z1920⟩,⟨(R u116 Z2649 116),Z7044,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4074,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5123 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,(R Z6721 u28 28),Z2031,Z2031⟩,⟨Z2863,Z7222,Z2863,Z2863⟩⟩,⟨⟨(R Z540 u76 76),(R Z4338 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1562 63),(R Z5269 u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2221,Z6805,Z2221,Z2221⟩,⟨Z3317,Z7464,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R Z4590 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6896,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3530,Z7708,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R Z7754 u28 28),(R u1 Z11 1)⟩,⟨(R u112 Z800 112),Z4688,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R u57 Z2518 57),Z6928,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3817,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨Z1950,(R Z5763 u109 109),Z1950,Z1950⟩,⟨(R Z2741 u61 61),Z7084,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4147 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5159 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2091 57),Z6745,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z7269,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4452,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1653 u94 94),Z5432,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2245,Z6833,Z2245,Z2245⟩,⟨Z3378,Z7541,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7808,(R u65 Z28 65)⟩,⟨Z864,(R Z4916 u84 84),Z864,Z864⟩,⟨(R u116 Z1847 116),Z5658,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2582 u52 52),Z6978,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1114,Z5047,Z1114,Z1114⟩,⟨Z1971,Z5807,Z1971,Z1971⟩,⟨Z2772,Z7155,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),Z4194,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5216,Z1374,Z1374⟩,⟨Z2163,Z6765,Z2163,Z2163⟩,⟨(R u57 Z3033 57),Z7328,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z677,Z4495,Z677,Z677⟩,⟨(R u65 Z1700 65),(R Z5456 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2280 112),Z6858,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z4956,Z940,Z940⟩,⟨Z1866,Z5693,Z1866,Z1866⟩,⟨Z2633,Z7017,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5092 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6057,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7202,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4234,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5252,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,⟨(R u116 Z3117 116),Z7416,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z705,Z4547,Z705,Z705⟩,⟨Z1750,(R Z5483 u109 109),Z1750,Z1750⟩,⟨(R u62 Z2368 62),Z6884,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,Z7624,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z4992,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,(R Z5726 u109 109),Z1924,Z1924⟩,⟨Z2658,Z7048,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z4087,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,(R Z5129 u84 84),Z1183,Z1183⟩,⟨(R (R Z2055 u48 48) u56 56),Z6726,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7234,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z545,Z4422,Z545,Z545⟩,⟨(R u93 Z1581 93),Z5275,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2225,Z6810,Z2225,Z2225⟩,⟨Z3322,Z7469,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z4607,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,Z5598,Z1782,Z1782⟩,⟨(R u112 Z2484 112),Z6901,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3546,Z7717,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7771,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5628 u109 109),Z1822,Z1822⟩,⟨(R u121 Z2538 121),Z6941,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5021 u109 109),Z1088,Z1088⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨Z2749,Z7103,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4157 u84 84) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5167 u84 84) u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7275,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u93 Z631 93),Z4470,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5437,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u12 Z2252 12),(R Z6840 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z7557,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7818,(R u65 Z32 65)⟩,⟨(R u90 Z899 90),Z4925,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 Z1852 116),(R Z5664 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2587 116),Z6986,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5060 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z5824 u109 109),Z1975,Z1975⟩,⟨(R u62 Z2789 62),Z7164,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4207,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5236,Z1384,Z1384⟩,⟨Z2171,Z6771,Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z7349,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z682,Z4506,Z682,Z682⟩,⟨Z1706,Z5464,Z1706,Z1706⟩,⟨Z2310,Z6863,Z2310,Z2310⟩,⟨Z3451,(R Z7596 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z956,Z4962,Z956,Z956⟩,⟨Z1893,Z5703,Z1893,Z1893⟩,⟨(R u116 Z2640 116),Z7026,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2838,Z7208,Z2838,Z2838⟩⟩,⟨⟨(R u12 Z496 12),Z4246,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5258,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,⟨(R u62 Z3193 62),Z7440,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4567,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z5497,Z1755,Z1755⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,Z7668,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4997,Z1046,Z1046⟩,⟨Z1930,Z5738,Z1930,Z1930⟩,⟨(R u116 Z2695 116),Z7060,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4100,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R Z5134 u84 84),Z1199,Z1199⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6733,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u120 Z2920 120),Z7244,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z551 12),Z4427,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u93 Z1591 93),Z5281,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2232,Z6814,Z2232,Z2232⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R Z4627 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z5603,Z1790,Z1790⟩,⟨(R u112 Z2491 112),(R Z6907 u28 28),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7778,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z4904 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1829,Z5641,Z1829,Z1829⟩,⟨(R u121 Z2547 121),Z6960,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z5027,Z1098,Z1098⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,⟨Z2758,(R Z7133 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨Z1341,(R Z5181 u84 84),Z1341,Z1341⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7283,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,Z4475,Z653,Z653⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u12 Z2262 12),(R Z6844 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7823,(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4929 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1856 116),Z5670,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2598 116),(R Z6993 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨(R Z1128 u94 94),(R Z5064 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5833 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7183,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u12 Z444 12),Z4215,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1389 u89 89),Z5241,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2180,Z6775,Z2180,Z2180⟩,⟨(R Z3069 u127 127),Z7379,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z689,(R Z4523 u109 109),Z689,Z689⟩,⟨Z1726,Z5469,Z1726,Z1726⟩,⟨(R Z2320 u61 61),Z6868,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3458,Z7609,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),Z4981,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,Z5712,Z1898,Z1898⟩,⟨(R u116 Z2645 116),Z7040,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5118 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6717,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2854 120),Z7216,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u12 Z503 12),Z4326,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1516 62),Z5263,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2216,Z6800,Z2216,Z2216⟩,⟨(R u63 Z3231 63),(R Z7449 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4575,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z5587,Z1761,Z1761⟩,⟨(R u63 Z2413 63),Z6892,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,Z7697,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3787,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1054 93),Z5003,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1936,Z5745,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7071,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5142 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u112 Z2071 112),Z6737,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2936 57),(R Z7250 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4435,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5288 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2236,Z6822,Z2236,Z2236⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z764 12),(R Z4641 u109 109),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1797,(R Z5609 u109 109),Z1797,Z1797⟩,⟨(R (R u112 Z2501 112) u128 128),Z6912,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3610,(R Z7743 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨(R u112 Z794 112),Z4679,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1814,(R Z5617 u109 109),Z1814,Z1814⟩,⟨Z2507,Z6924,Z2507,Z2507⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3806,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1067 93),Z5010,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨Z2719,Z7078,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R Z4142 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),(R Z5151 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7266,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4448,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1638,Z5305,Z1638,Z1638⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,Z7802,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4911 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u52 52),Z5654,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2560,Z6968,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z1966,Z5802,Z1966,Z1966⟩,⟨(R Z2769 u125 125),Z7148,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4182 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1364 u28 28),Z5211,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2160,Z6760,Z2160,Z2160⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7303,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z673,Z4490,Z673,Z673⟩,⟨(R u65 Z1694 65),Z5450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2274 112),Z6852,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,(R Z7588 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7834,(R u1 Z41 1)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨Z1862,(R Z5681 u109 109),Z1862,Z1862⟩,⟨Z2613,Z7009,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5089 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5957,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7195,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z473,Z4230,Z473,Z473⟩,⟨(R u90 Z1424 90),Z5248,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2188 u122 122),Z6785,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7412,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4539,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z5477,Z1743,Z1743⟩,⟨(R u62 Z2358 62),Z6877,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z7619,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z4987,Z976,Z976⟩,⟨(R Z1921 u109 109),Z5720,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2651,Z7045,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z4078,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5125 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),Z6723,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2877 u127 127),Z7223,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4350,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1563 63),Z5271,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2222,Z6806,Z2222,Z2222⟩,⟨Z3318,Z7465,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),Z4599,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1767,Z5593,Z1767,Z1767⟩,⟨(R (R Z2453 u109 109) u127 127),Z6897,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3531,Z7709,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7759 u28 28),(R u1 Z12 1)⟩,⟨(R u112 Z804 112),Z4695,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨(R u57 Z2521 57),Z6938,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3818,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨Z1951,(R Z5764 u109 109),Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z7096,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5160 u84 84),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u57 Z2095 57),Z6747,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z7271,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4455,Z621,Z621⟩,⟨(R (R Z1654 u94 94) u128 128),Z5433,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u12 Z2246 12),Z6834,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3380,Z7542,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z7809,(R u65 Z29 65)⟩,⟨Z877,(R Z4917 u84 84),Z877,Z877⟩,⟨Z1848,Z5659,Z1848,Z1848⟩,⟨(R Z2584 u52 52),(R Z6982 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z1115,Z5049,Z1115,Z1115⟩,⟨Z1972,Z5809,Z1972,Z1972⟩,⟨(R u62 Z2777 62),Z7158,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨Z2166,Z6766,Z2166,Z2166⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z678,Z4498,Z678,Z678⟩,⟨(R u65 Z1701 65),Z5458,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2285 112),Z6859,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z4957,Z941,Z941⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R Z2634 u52 52),Z7018,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5094 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6061 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z7203,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4235,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2198,Z6790,Z2198,Z2198⟩,⟨(R (R Z3120 u122 122) u128 128),Z7418,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4554,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5484 u109 109),Z1751,Z1751⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6885,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3508,Z7627,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z4993,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1925,(R Z5727 u109 109),Z1925,Z1925⟩,⟨Z2659,Z7049,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z333 71),(R Z4091 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1187,(R (R Z5130 u84 84) u109 109),Z1187,Z1187⟩,⟨(R (R Z2056 u48 48) u56 56),Z6727,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7238 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u12 Z547 12),Z4423,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1582 93),(R Z5277 u109 109),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2226,Z6811,Z2226,Z2226⟩,⟨Z3326,Z7470,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4608,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5599,Z1787,Z1787⟩,⟨(R u112 Z2485 112),Z6903,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3547,Z7719,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7772,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R Z5630 u109 109),Z1823,Z1823⟩,⟨(R u121 Z2541 121),Z6942,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1090,Z5023,Z1090,Z1090⟩,⟨Z1955,Z5777,Z1955,Z1955⟩,⟨Z2751,Z7104,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4159 u84 84) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5168 u84 84) u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2123 121),Z6752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7277,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u93 Z637 93),Z4471,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨Z2256,(R Z6841 u28 28),Z2256,Z2256⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z7819,(R u65 Z33 65)⟩,⟨(R u90 Z907 90),Z4926,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1853,Z5666,Z1853,Z1853⟩,⟨(R u116 Z2589 116),Z6987,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨(R Z1124 u94 94),(R Z5061 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z5826 u109 109),Z1976,Z1976⟩,⟨(R u62 Z2790 62),Z7167,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z436 u89 89),Z4208,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1386,Z5237,Z1386,Z1386⟩,⟨Z2173,Z6772,Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,Z4514,Z683,Z683⟩,⟨Z1712,(R Z5465 u109 109),Z1712,Z1712⟩,⟨(R Z2316 u61 61),Z6864,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3452,Z7605,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨Z1894,Z5708,Z1894,Z1894⟩,⟨(R u116 Z2642 116),Z7027,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4050 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5115 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6714,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2843 63),Z7209,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u12 Z497 12),Z4247,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5259,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2209,(R Z6796 u28 28),Z2209,Z2209⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7444 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5499,Z1758,Z1758⟩,⟨(R u126 Z2393 126),Z6889,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,(R Z7689 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨(R Z1047 u29 29),Z4998,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1931,Z5739,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7062,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4102,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5136 u84 84),Z1203,Z1203⟩,⟨(R u112 Z2067 112),Z6734,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7247,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u12 Z553 12),Z4430,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1604 u127 127),Z5283,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2233,Z6815,Z2233,Z2233⟩,⟨Z3337,Z7493,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4628 u109 109),Z758,Z758⟩,⟨Z1791,Z5604,Z1791,Z1791⟩,⟨(R u112 Z2493 112),Z6909,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3574,(R Z7733 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7797,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4906 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5643,Z1831,Z1831⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,(R Z5030 u109 109),Z1100,Z1100⟩,⟨Z1961,(R Z5790 u109 109),Z1961,Z1961⟩,⟨Z2761,Z7141,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R Z4171 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5185 u84 84),Z1355,Z1355⟩,⟨Z2147,Z6756,Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z7284,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4477,Z654,Z654⟩,⟨(R u1 Z1674 1),Z5444,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 Z2269 112),(R Z6847 u28 28),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3425,Z7579,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7824,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z4931,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1858 116),Z5674,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2599 116),(R Z6994 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨Z1129,(R (R Z5065 u84 84) u109 109),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),Z7189,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z451 12),Z4218,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R Z1390 u89 89),Z5242,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2183 u122 122),Z6779,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3071,Z7384,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4529,Z691,Z691⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R Z2321 u61 61),Z6869,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),Z4982,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5713,Z1900,Z1900⟩,⟨(R u116 Z2646 116),Z7041,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4063,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5119 u84 84) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6718,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2855 120),(R Z7217 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z519,Z4330,Z519,Z519⟩,⟨(R u62 Z1520 62),Z5264,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2217,Z6801,Z2217,Z2217⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7461,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5588,Z1762,Z1762⟩,⟨(R u63 Z2417 63),Z6893,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3525,Z7701,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3789,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1056,(R Z5004 u109 109),Z1056,Z1056⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7072 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5144 u84 84),Z1210,Z1210⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6738 u28 28),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z2937 57),(R Z7252 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4436,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5290 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2237,Z6824,Z2237,Z2237⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z770 12),(R Z4642 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1799,Z5611,Z1799,Z1799⟩,⟨(R (R u112 Z2503 112) u128 128),Z6913,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3611,(R Z7744 u28 28),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z7751 u28 28),(R u1 Z6 1)⟩,⟨Z798,Z4686,Z798,Z798⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z189 u76 76),Z3808,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1072,Z5012,Z1072,Z1072⟩,⟨Z1945,Z5759,Z1945,Z1945⟩,⟨Z2735,Z7079,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z4143 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5153 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4450,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1640,Z5308,Z1640,Z1640⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7803,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4913 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z5655 u109 109),Z1845,Z1845⟩,⟨Z2579,Z6971,Z2579,Z2579⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1109,Z5043,Z1109,Z1109⟩,⟨Z1968,Z5803,Z1968,Z1968⟩,⟨(R Z2770 u125 125),Z7153,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4183 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5212,Z1372,Z1372⟩,⟨Z2161,Z6763,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z675,Z4492,Z675,Z675⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2276,Z6856,Z2276,Z2276⟩,⟨Z3437,(R Z7589 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7837,(R u1 Z42 1)⟩,⟨Z930,Z4954,Z930,Z930⟩,⟨(R u116 Z1863 116),(R Z5683 u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2629,Z7011,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),Z3884,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5090 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6005,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7197,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4231,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1427,Z5249,Z1427,Z1427⟩,⟨Z2189,Z6786,Z2189,Z2189⟩,⟨(R u116 Z3105 116),(R Z7413 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z703 u94 94),Z4545,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R u62 Z2365 62),Z6878,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,Z7620,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4989,Z982,Z982⟩,⟨(R Z1922 u109 109),Z5721,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2655,Z7046,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z4082,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5127 u84 84),Z1177,Z1177⟩,⟨(R Z2053 u56 56),Z6724,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7224,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z543 u76 76),Z4351,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1574 u29 29),Z5272,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2223,Z6807,Z2223,Z2223⟩,⟨Z3319,Z7467,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),Z4602,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,Z5594,Z1773,Z1773⟩,⟨(R u112 Z2481 112),Z6898,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3534,Z7713,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7769,(R u1 Z13 1)⟩,⟨(R Z805 u76 76),Z4702,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,(R Z5626 u109 109),Z1819,Z1819⟩,⟨(R u57 Z2522 57),Z6939,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3821,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1081,Z5017,Z1081,Z1081⟩,⟨Z1952,(R Z5766 u109 109),Z1952,Z1952⟩,⟨(R Z2744 u61 61),(R Z7097 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),(R Z5163 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2112 121),Z6749,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4462,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5434,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2250,Z6835,Z2250,Z2250⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7812,(R u65 Z30 65)⟩,⟨(R Z885 u26 26),(R Z4919 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1849,Z5661,Z1849,Z1849⟩,⟨Z2585,Z6984,Z2585,Z2585⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1118,Z5052,Z1118,Z1118⟩,⟨Z1973,Z5812,Z1973,Z1973⟩,⟨(R u62 Z2780 62),Z7159,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5220,Z1376,Z1376⟩,⟨Z2167,Z6767,Z2167,Z2167⟩,⟨(R u121 Z3046 121),Z7335,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,Z4499,Z679,Z679⟩,⟨(R u65 Z1703 65),Z5460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2292 u76 76),Z6860,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z4958 u109 109),Z942,Z942⟩,⟨Z1877,Z5696,Z1877,Z1877⟩,⟨(R Z2635 u52 52),Z7022,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5096 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z6345,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z7204,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),Z4238,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5254,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2200,Z6793,Z2200,Z2200⟩,⟨(R u62 Z3191 62),Z7419,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4559 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5486 u109 109),Z1752,Z1752⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6886,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3509,Z7639,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4994 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1928,(R Z5728 u109 109),Z1928,Z1928⟩,⟨Z2665,Z7050,Z2665,Z2665⟩⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,⟨Z1193,(R Z5132 u84 84),Z1193,Z1193⟩,⟨(R u112 Z2058 112),Z6731,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7241,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u12 Z548 12),Z4424,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1585,Z5279,Z1585,Z1585⟩,⟨Z2228,Z6812,Z2228,Z2228⟩,⟨Z3327,Z7473,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5600 u109 109),Z1788,Z1788⟩,⟨(R u112 Z2487 112),Z6905,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3550,Z7723,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7775,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u121 Z2542 121),Z6948,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,Z5024,Z1092,Z1092⟩,⟨Z1956,Z5779,Z1956,Z1956⟩,⟨Z2755,Z7114,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z4166 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5170 u84 84) u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z6753,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7278,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z647 u109 109),Z4473,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),Z5439,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u12 Z2257 12),(R Z6842 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3388,Z7570,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7820,(R u65 Z34 65)⟩,⟨(R u90 Z908 90),Z4927,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 Z1854 116),Z5667,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2590 116),Z6988,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨(R Z1126 u94 94),(R Z5062 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5828 u109 109),Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z7169,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z440,Z4210,Z440,Z440⟩,⟨Z1387,Z5238,Z1387,Z1387⟩,⟨Z2175,Z6773,Z2175,Z2175⟩,⟨(R u121 Z3059 121),(R Z7359 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z685,Z4515,Z685,Z685⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨(R Z2318 u61 61),Z6865,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3454,Z7607,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4979,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R Z5709 u109 109),Z1895,Z1895⟩,⟨(R u116 Z2643 116),Z7038,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4051 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5116 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6715,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u56 56),Z7210,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u12 Z499 12),Z4248,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5260 u109 109),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2210,Z6798,Z2210,Z2210⟩,⟨(R u126 Z3207 126),(R Z7445 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4571,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z5501,Z1759,Z1759⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R Z7690 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z153,Z3784,Z153,Z153⟩,⟨(R Z1049 u29 29),Z5000,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7064,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4103,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5138 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2068 120),Z6735,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7248 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4431,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1606,(R Z5286 u109 109),Z1606,Z1606⟩,⟨Z2234,Z6818,Z2234,Z2234⟩,⟨Z3341,Z7494,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z759 12),(R Z4631 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1793,Z5606,Z1793,Z1793⟩,⟨(R u112 Z2495 112),Z6910,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7798,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4908 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨(R u121 Z2550 121),Z6964,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,(R Z5031 u109 109),Z1101,Z1101⟩,⟨Z1962,(R Z5791 u109 109),Z1962,Z1962⟩,⟨Z2764,Z7145,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4172 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5188 u84 84),Z1358,Z1358⟩,⟨Z2151,Z6757,Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7286,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4478,Z657,Z657⟩,⟨(R u1 Z1675 1),Z5445,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2270,Z6848,Z2270,Z2270⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z7826,(R u1 Z38 1)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨Z1859,Z5675,Z1859,Z1859⟩,⟨(R u116 Z2602 116),(R Z6995 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5067 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2806 126),Z7191,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4219,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1391 u89 89),Z5243,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2185 u122 122),Z6780,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7398,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z693,Z4530,Z693,Z693⟩,⟨Z1734,(R Z5473 u109 109),Z1734,Z1734⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3491,Z7613,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z4983 u109 109),Z969,Z969⟩,⟨Z1903,Z5715,Z1903,Z1903⟩,⟨(R u116 Z2647 116),Z7042,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4070,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5121 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6719,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2857 120),Z7219,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z535,Z4331,Z535,Z535⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2219,Z6802,Z2219,Z2219⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7462,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4583,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5589,Z1763,Z1763⟩,⟨(R Z2423 u48 48),Z6894,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3527,Z7705,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3801,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1058 93),Z5006,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1939,(R Z5753 u109 109),Z1939,Z1939⟩,⟨(R u116 Z2706 116),Z7074,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4123 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R Z5146 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 Z2074 112),Z6739,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z2939 57),(R Z7253 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4439 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5298,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2238,Z6825,Z2238,Z2238⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z772,(R Z4643 u109 109),Z772,Z772⟩,⟨Z1805,Z5612,Z1805,Z1805⟩,⟨(R (R u112 Z2504 112) u128 128),Z6919,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3613,(R Z7747 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z7753 u28 28),(R u1 Z7 1)⟩,⟨(R u112 Z799 112),Z4687,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1816,Z5620,Z1816,Z1816⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3809,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R Z5013 u109 109),Z1076,Z1076⟩,⟨Z1949,(R Z5762 u109 109),Z1949,Z1949⟩,⟨(R Z2740 u61 61),Z7082,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4146 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),(R Z5155 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7268,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z599,Z4451,Z599,Z599⟩,⟨Z1649,Z5431,Z1649,Z1649⟩,⟨Z2244,Z6832,Z2244,Z2244⟩,⟨Z3376,Z7539,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7804,(R u65 Z27 65)⟩,⟨(R Z859 u89 89),(R Z4915 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1846,Z5657,Z1846,Z1846⟩,⟨(R Z2581 u52 52),Z6976,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨Z1969,Z5805,Z1969,Z1969⟩,⟨(R Z2771 u125 125),Z7154,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5214 u109 109),Z1373,Z1373⟩,⟨Z2162,Z6764,Z2162,Z2162⟩,⟨(R u57 Z3032 57),Z7325,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z676,Z4494,Z676,Z676⟩,⟨(R u65 Z1698 65),Z5454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2279 112),Z6857,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3439,(R Z7590 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7839,(R u1 Z44 1)⟩,⟨Z938,Z4955,Z938,Z938⟩,⟨(R u116 Z1864 116),(R Z5685 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2632,Z7012,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),Z3885,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5091 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z7198,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4232,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R Z5250 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2194,Z6788,Z2194,Z2194⟩,⟨(R u116 Z3106 116),Z7415,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z704 u94 94),Z4546,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R Z5482 u109 109),Z1749,Z1749⟩,⟨(R u62 Z2367 62),Z6880,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7623,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z4991,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1923 u109 109),Z5723,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2656,Z7047,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z4083,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5128 u84 84),Z1182,Z1182⟩,⟨(R (R Z2054 u48 48) u56 56),Z6725,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2908 120),Z7227,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z544 u76 76),Z4362,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u93 Z1580 93),Z5273,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2224,(R Z6808 u28 28),Z2224,Z2224⟩,⟨Z3321,Z7468,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4603,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,Z5596,Z1779,Z1779⟩,⟨(R u112 Z2482 112),Z6900,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3545,Z7714,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7770,(R u1 Z14 1)⟩,⟨Z811,Z4703,Z811,Z811⟩,⟨Z1820,(R Z5627 u109 109),Z1820,Z1820⟩,⟨(R u121 Z2535 121),Z6940,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨Z1953,Z5774,Z1953,Z1953⟩,⟨(R Z2745 u61 61),Z7100,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4154 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5166 u84 84) u109 109),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z6750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7274,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4463,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5435 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u12 Z2251 12),(R Z6839 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7814,(R u65 Z31 65)⟩,⟨(R u90 Z895 90),Z4922,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1850 116),Z5663,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2586 u52 52),Z6985,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨Z1121,(R Z5058 u84 84),Z1121,Z1121⟩,⟨Z1974,(R Z5823 u109 109),Z1974,Z1974⟩,⟨(R u62 Z2781 62),Z7163,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5235,Z1377,Z1377⟩,⟨Z2169,Z6768,Z2169,Z2169⟩,⟨(R u121 Z3047 121),Z7339,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,Z4500,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2297,Z6862,Z2297,Z2297⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R Z2637 u52 52),Z7023,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3939,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5098 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6597,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2836 63),Z7207,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z493,Z4240,Z493,Z493⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5256,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R u62 Z3192 62),Z7420,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4566,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5495,Z1753,Z1753⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6887,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3510,Z7660,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4996,Z1023,Z1023⟩,⟨Z1929,(R Z5730 u109 109),Z1929,Z1929⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7052,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4099,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1194,(R Z5133 u84 84),Z1194,Z1194⟩,⟨(R u112 Z2061 112),Z6732,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7243,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u12 Z550 12),Z4426,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2230,Z6813,Z2230,Z2230⟩,⟨Z3328,Z7479,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),Z4615,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨(R u112 Z2489 112),Z6906,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3555,Z7727,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7777,(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4716,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,Z5639,Z1827,Z1827⟩,⟨(R u121 Z2544 121),Z6955,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1097,Z5025,Z1097,Z1097⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2757,Z7124,Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4167 u84 84),Z386,Z386⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5179 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2131 u109 109),(R Z6754 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3018,Z7279,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4474,Z652,Z652⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u12 Z2258 12),(R Z6843 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7822,Z35⟩,⟨Z909,Z4928,Z909,Z909⟩,⟨Z1855,Z5668,Z1855,Z1855⟩,⟨Z2596,Z6991,Z2596,Z2596⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z5063 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5830 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2795 u56 56),Z7181,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u12 Z441 12),Z4214,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R Z1388 u89 89),(R Z5239 u109 109),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2177,Z6774,Z2177,Z2177⟩,⟨(R u121 Z3060 121),Z7372,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z687,Z4518,Z687,Z687⟩,⟨Z1724,Z5468,Z1724,Z1724⟩,⟨(R Z2319 u61 61),Z6866,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3456,Z7608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4980,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z5711,Z1897,Z1897⟩,⟨(R u116 Z2644 116),Z7039,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5117 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6716,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2852 120),Z7211,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u12 Z500 12),Z4322,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1515 62),Z5262,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7446 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4574,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z5504,Z1760,Z1760⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,⟨Z3521,(R Z7693 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3786,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1051 93),Z5002,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1935,Z5743,Z1935,Z1935⟩,⟨(R u116 Z2700 116),Z7069,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4107,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5140 u84 84) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6736,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z2935 57),(R Z7249 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4434,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1614,(R Z5287 u109 109),Z1614,Z1614⟩,⟨Z2235,Z6821,Z2235,Z2235⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨Z761,(R Z4635 u109 109),Z761,Z761⟩,⟨Z1796,Z5608,Z1796,Z1796⟩,⟨(R u112 Z2498 112),Z6911,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3609,(R Z7742 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7799,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4909 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z5648,Z1836,Z1836⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,(R Z5032 u109 109),Z1102,Z1102⟩,⟨Z1963,(R Z5792 u109 109),Z1963,Z1963⟩,⟨(R Z2766 u125 125),Z7146,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4175 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1361,Z5209,Z1361,Z1361⟩,⟨Z2157,Z6758,Z2157,Z2157⟩,⟨(R u57 Z3022 57),Z7289,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4480,Z663,Z663⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2271,Z6849,Z2271,Z2271⟩,⟨Z3428,Z7583,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7827,(R u1 Z39 1)⟩,⟨Z919,Z4933,Z919,Z919⟩,⟨(R u116 Z1860 116),Z5676,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2605,(R Z6996 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5069 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),(R Z7192 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4222 u109 109),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1393 u89 89),Z5245,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2186 u122 122),Z6782,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7400,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z696,Z4531,Z696,Z696⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u62 Z2354 62),Z6874,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨Z971,Z4985,Z971,Z971⟩,⟨(R Z1919 u109 109),(R Z5717 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2648 116),(R Z7043 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4071,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5122 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6720,Z2030,Z2030⟩,⟨(R u120 Z2858 120),Z7220,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z538,Z4334,Z538,Z538⟩,⟨(R u63 Z1560 63),Z5268,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7463,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R Z5590 u109 109),Z1764,Z1764⟩,⟨(R u112 Z2432 112),Z6895,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3528,Z7707,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3803,Z164,Z164⟩,⟨(R u93 Z1060 93),Z5007,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7075,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4131 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R Z5148 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),Z6740,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2940 57),Z7261,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4446,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5299,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2239,Z6828,Z2239,Z2239⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z775 12),(R Z4644 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1808,Z5613,Z1808,Z1808⟩,⟨(R (R u112 Z2505 112) u128 128),Z6920,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3614,(R Z7748 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42831 ok42831)
