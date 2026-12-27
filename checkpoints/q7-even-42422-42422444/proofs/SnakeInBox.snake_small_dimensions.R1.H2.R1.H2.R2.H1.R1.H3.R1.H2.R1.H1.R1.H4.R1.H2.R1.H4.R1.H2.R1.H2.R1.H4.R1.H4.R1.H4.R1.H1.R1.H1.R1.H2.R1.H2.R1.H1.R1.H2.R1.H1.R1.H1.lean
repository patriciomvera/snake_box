import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30420 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900822189384204346) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 1044946173351772168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943847) (lf 1044946177378304068) (lf 16040943847) (lf 16040943847))) (node (node (lf 1138699) (lf 702645112806801432) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 8634058113476532584506) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1044926382947483668) (lf 7449747535) (lf 7449747535)) (lf 3187075)) (node (node (lf 14027071633) (lf 8412553052910864777244) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 15704391786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419007622332438) (lf 828755800259641370) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522875)) (node (node (lf 88520954929289) (lf 15704342568) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 9127813128) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 7305703377987562766374) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457393))) (node (node (node (lf 1597575) (lf 14362435670) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 12214730806) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107132035209) (lf 82472767504396) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007715) (lf 1071984267951456326) (lf 1007715) (lf 1007715))) (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 13422559304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 114359142055956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326221)) (node (node (lf 46731190542357) (lf 7822320292945868685340) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 963882478497087564) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844702937114) (lf 122056126218266) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490121)) (node (node (lf 85232590957989897410068490) (lf 1026940568519524392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 13556998218) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 12349423658) (lf 131407277777123) (lf 131407277777123)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 1106040) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 1035927977370370102) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 6494001588452941152268) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479)) (node (node (lf 1302673) (lf 8412697165899917639704) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 828755799991205910) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 14295474325) (lf 1026906484464451612) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311014) (lf 981901274516242516) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245099727) (lf 104464342564896) (lf 122610245099727) (lf 122610245099727)) (lf 3359063)) (node (node (lf 1286173) (lf 8412553061706957799468) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 6493929528659879837704) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 104465416306736) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 10201653272))) (node (node (node (lf 581639) (lf 117657073287254) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8043699252721969889338) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 15570403340) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1007707)) (node (node (lf 3288473613) (lf 85769960357916) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 111060741341206) (lf 1744981) (lf 1744981)) (lf 3457321)) (node (node (lf 100615985488019) (lf 954865381221548072) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124077) (lf 1053959968602800214) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 130852622024736) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 87971467575436) (lf 8633977040986658373676) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 93467615510536) (lf 1630279) (lf 1630279)) (node (lf 13355992207350703931434) (lf 1071971072872398928) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 94567328481320)))) (node (node (node (node (lf 548875) (lf 13422362631) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 837769592691966006) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 15570370568) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 130855037943876) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 1026904284635398168) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1035930175722487866) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1044931880505704468) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 1812111379) (lf 837755300651417628) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 8412670170690432434248) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804653068487) (lf 7674638252865355120666) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 101715631349909) (lf 1053952271081603112) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161584323) (lf 10067288086) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 127555698212902) (lf 125909316706469) (lf 125909316706469)) (lf 3391859))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 88521290481808) (lf 918834387595395126) (lf 88521290481808) (lf 88521290481808)) (node (lf 1044945627757707400) (lf 7231817308207136849932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811059) (lf 122059347443786) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 128653061865496) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 13422690376) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 7010456384819777716246) (lf 62127843418185) (lf 62127843418185)) (lf 3260687)) (node (node (lf 10268876947) (lf 918820093944234012) (lf 10268876947) (lf 10268876947)) (node (lf 11437260579116744491030) (lf 981896876469731404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 91270202834976) (lf 122610245001371) (lf 122610245001371)) (lf 3391821)) (node (node (lf 102814874558611) (lf 8053850152) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128261) (lf 15972917358) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407277777095) (lf 108863060230186) (lf 131407277777095) (lf 131407277777095)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 918844284475113544) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 109963645616186) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 1044928581433901068) (lf 129207314768067) (lf 129207314768067)) (lf 7986667575)) (node (node (lf 1433739) (lf 8634103130781108699160) (lf 1433739) (lf 1433739)) (node (lf 96768634470540) (lf 128657088397396) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 1044931880639922198) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 47832447000599) (lf 11543085096) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 116555749523540) (lf 12416639129) (lf 12416639129)) (node (lf 14967038159) (lf 1044942876427452448) (lf 14967038159) (lf 14967038159)) (lf 3440987)) (node (node (lf 15944730714125) (lf 837764096744439852) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 84671522357256) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 111062486171696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 981868290979348504))) (node (node (node (lf 1630343) (lf 9060614240) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 8043735281518988918842) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 82473304375316) (lf 112713566560397) (lf 112713566560397)) (lf 2023663)) (node (node (lf 5435957257) (lf 8486276978811053899804) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 15301640288) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685190164) (lf 122055857782806) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3309867)) (node (node (lf 7895918115861830975622) (lf 1026922976333217832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 1035947769116541018) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 91270471270436) (lf 15772459235) (lf 15772459235)) (lf 3359079)) (node (node (lf 2214846491) (lf 954857685445673004) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1044931879700398088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 1071978769453793374) (lf 129207851638955) (lf 129207851638955)) (lf 9060483112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 7231790286609372577804) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317723713584) (lf 8191264204709729747014) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1663115) (lf 774702706844860440) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 1035930176930496570) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7453367392674450538516) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1035937873511891016) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553951382) (lf 7305793443383040573466) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227973)) (node (node (lf 828750302635278484) (lf 112157702848552) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235342531) (lf 11141079078) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 1044943976341749798) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375481))) (node (node (node (lf 872488965) (lf 15436144742) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 8412679167994082541622) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 84671790792716) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 122059750096976) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 900803496411463704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 7010483406417541988374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195157)) (node (node (lf 14295408787) (lf 8412679153700431380508) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 1035940072535146572) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489179290) (lf 828759099197227040) (lf 122060489179290) (lf 122060489179290)) (lf 3211601)) (node (node (lf 120407194820755) (lf 128650914381864) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681079912863791333380) (lf 76974940848136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1044949474168406058) (lf 128108608413863) (lf 128108608413863)) (lf 1105931))) (node (node (node (lf 11074183301) (lf 109960223260744) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 119859250413626) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 12349177868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781975)) (node (node (lf 1695879) (lf 83570937692184) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 14362083414) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1071957876451164182) (lf 14295916739) (lf 14295916739)) (lf 3178785)) (node (node (lf 84023517546408279848181766) (lf 1026915279751708712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1053958869091172436) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 8781541979780278698016) (lf 193520556818512) (lf 193520556818512)) (lf 3318163)) (node (node (lf 33537050976269) (lf 117659287601196) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840311429) (lf 828752500516749320) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638249700) (lf 130853695766576) (lf 15638249700) (lf 15638249700)) (lf 10469212167))) (node (node (node (lf 79791760605864921497911300) (lf 128652189565034) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 8634031091878768312378) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 84672327663636) (lf 936861435992506508) (lf 936861435992506508)) (lf 1958079)) (node (node (lf 9731940489) (lf 100066027552796) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 983136) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 6125039693076896153626) (lf 117112082825364) (lf 117112082825364)) (lf 3522861)) (node (node (lf 1253401) (lf 13422362664) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 126451891093600) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 828759099465662500) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 2080595991) (lf 981879284820557868) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 7453367386077380771848) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207784521898) (lf 114361960628286) (lf 129207784521898) (lf 129207784521898)) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 14227767307) (lf 1335429) (lf 1335429)) (node (lf 53328528744465) (lf 12214599734) (lf 53328528744465) (lf 53328528744465)) (node (lf 128106595147913) (lf 828744804203675660) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007735) (lf 8191291226307494019142) (lf 1007735) (lf 1007735))) (node (node (lf 81000833945388945089052676) (lf 8633913979596758794264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 112163608428616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 108861583835156) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 12349374612) (lf 8634031101774372962380) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 8781541976481743814682) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 1269787) (lf 116556286296104) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1507451) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1071984265803972646) (lf 61029808136231) (lf 61029808136231)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 15704342539) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 981884782378696758) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7674566187574735667212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 15571075166) (lf 958565) (lf 958565))) (node (node (lf 647215) (lf 8634031073187070640152) (lf 647215) (lf 647215)) (node (lf 11068316684945203691532) (lf 128656551526476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912791199944) (lf 8781370837496880168982) (lf 114912791199944) (lf 114912791199944)) (lf 3211543)) (node (node (lf 117108257235077) (lf 1026906483659112476) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 8634040113371674230868) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 12349341728) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 8043492070650799079562) (lf 8633895976193365557292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 1044916486537379848) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 936849889374634032) (lf 135805726941383) (lf 135805726941383)) (lf 702645114081869848))) (node (node (node (lf 1105927) (lf 963886877818667092) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8781541968785162420236) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161204)) (node (node (lf 7600842271574581133446) (lf 954848888546983964) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 14362214486) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1044942875756363798) (lf 14430134419) (lf 14430134419)) (lf 3162407)) (node (node (lf 118207768879251) (lf 963870381587218472) (lf 118207768879251) (lf 118207768879251)) (node (lf 12752216234) (lf 1053959967663194198) (lf 12752216234) (lf 12752216234)) (node (lf 1859683) (lf 8191291205416773091360) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 828753600028393480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 13289062470) (lf 61030076801099) (lf 61030076801099)) (lf 900805696709787676))) (node (node (node (lf 684626317392527492) (lf 7822122132363240767512) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333091880732508196) (lf 8412679170193105797178) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 7305631310497920057364) (lf 1695823) (lf 1695823)) (lf 16577716415)) (node (node (lf 10805715081) (lf 8412535038512355262492) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 15301804132) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 7674566195271317061658) (lf 52232641470487) (lf 52232641470487)) (lf 3408183)) (node (node (lf 18143619751945) (lf 14630469672) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 1053967665184194660) (lf 12819292319) (lf 12819292319)) (node (lf 8634112179769926238370) (lf 108862657576996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244399)) (node (node (lf 6375596055) (lf 8634112148975479734316) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 108860778528776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929871) (lf 108864805060676) (lf 62129856929871) (lf 62129856929871)) (lf 94567329103916))))) (node (node (node (node (node (lf 286725) (lf 981886982677020730) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 7527109351664846848054) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 114362363281476) (lf 16040943823) (lf 16040943823))) (node (node (lf 106507) (lf 774702701744554008) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 981886980865081402) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7305676346494193844244) (lf 5302214727) (lf 5302214727)) (lf 3195139)) (node (node (lf 14027202705) (lf 8486340029205837201436) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 15704457322) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631495) (lf 7305676349792728727578) (lf 122609976631495) (lf 122609976631495)) (lf 3178813)) (node (node (lf 101715631349911) (lf 917544) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033746499) (lf 720652914045222924) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245796859940) (lf 96768163708966) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3482023))) (node (node (node (lf 1204363) (lf 14630838362) (lf 1204363) (lf 1204363)) (node (lf 725166411895472272) (lf 12214796342) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1044949476249747652) (lf 1044917586317459468) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007699) (lf 114362765934666) (lf 1007699) (lf 1007699))) (node (node (lf 112710479126669) (lf 10201333784) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 15570468884) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 46731190509573) (lf 7896125283639350624284) (lf 46731190509573) (lf 46731190509573)) (node (lf 30239992635415) (lf 8412697194487219961932) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388194831515674) (lf 15570518042) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195211)) (node (node (lf 87421711769747) (lf 119854821228584) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 13959651408) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 107763548586026) (lf 128108608643271) (lf 128108608643271)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 983051) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969251) (lf 1035927977907241014) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314784459) (lf 1044926382410612748) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447)) (node (node (lf 1433745) (lf 8634058094784834912280) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 14227865684) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 93468555034646) (lf 5839167571) (lf 5839167571)) (lf 3490073)) (node (node (lf 14295408773) (lf 1026906485001322524) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974287310998) (lf 981901275053113428) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14967070935) (lf 7453367399271520305184) (lf 14967070935) (lf 14967070935)) (lf 3424599)) (node (node (lf 18143888236565) (lf 8486340038001930223660) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 82472499068936) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 107763951239216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10200743947))) (node (node (node (lf 1122439) (lf 119856096542810) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8412634134196832010298) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 130851279847436) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1007675)) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304900) (lf 1044946174291296278) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3522857)) (node (node (lf 118209782145171) (lf 963872580610506792) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 117655798153302) (lf 4094124061) (lf 4094124061)) (node (lf 6913024067) (lf 1071984265401319456) (lf 6913024067) (lf 6913024067)) (lf 3457381)) (node (node (lf 86321998758028) (lf 900814490990870572) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 1044928581165465608) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 14899675230) (lf 131407411962059) (lf 131407411962059)) (lf 327687)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 8412553067204515938358) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 130851011411976) (lf 44535120437257) (lf 44535120437257)) (node (lf 1076488969238724782) (lf 1071984267817238596) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155211) (lf 83570937102360) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 102262635233338) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 936849887495585812) (lf 7449731143) (lf 7449731143)) (lf 3482023)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (node (lf 11879694480) (lf 954873080219074632) (lf 11879694480) (lf 11879694480)) (node (lf 122609976533143) (lf 96767358402586) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 101715094446217) (lf 109958679560232) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235326147) (lf 10067337238) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1044939578295173158) (lf 128108474179749) (lf 128108474179749)) (lf 3424627))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 88521156264080) (lf 954863184614424630) (lf 88521156264080) (lf 88521156264080)) (node (lf 1044949476249747592) (lf 7305604284502109274124) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 679987) (lf 15570911306) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 10201464856) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 13422755912) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 1044919786011836438) (lf 62128917192781) (lf 62128917192781)) (lf 3293455)) (node (node (lf 117108257235091) (lf 7896161312436369653788) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 981896877006602316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1044926383752790048) (lf 120410684874907) (lf 120410684874907)) (lf 3457357)) (node (node (lf 120407060603027) (lf 1035953265466703912) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150469) (lf 7231754255613330292744) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777063) (lf 1044943976610185258) (lf 131407277777063) (lf 131407277777063)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 963880280480464968) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 96766418878476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023655)) (node (node (lf 1695883) (lf 1026904285978066968) (lf 1695883) (lf 1695883)) (node (lf 95119165653132) (lf 14227996756) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151123) (lf 8781442895090918227990) (lf 5839151123) (lf 5839151123)) (lf 3277083)) (node (node (lf 47832447049751) (lf 918828887084204072) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416630936) (lf 116556286394452) (lf 12416630936) (lf 12416630936)) (node (lf 14967038111) (lf 7674737335355692335136) (lf 14967038111) (lf 14967038111)) (lf 3473755)) (node (node (lf 33537051025429) (lf 109962706092076) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907571875973) (lf 6493974564656153624584) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 114361021104176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026904287253135384))) (node (node (node (lf 1122313) (lf 9060679776) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 954865382027067450) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 1044917586854330388) (lf 114912724033677) (lf 114912724033677)) (lf 2023647)) (node (node (lf 3288604689) (lf 8633850931400998748188) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 15435874400) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 15570485270) (lf 117112149942421) (lf 117112149942421)) (lf 3375405)) (node (node (lf 7896026202252887867526) (lf 1035930175722176552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 1053962167626055770) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 1044926384021225508) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 2214846487) (lf 954857687056285740) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 12349145096) (lf 118210990497987) (lf 118210990497987)) (node (lf 130857656139978) (lf 130857454469230) (lf 130857656139978) (lf 130857656139978)) (lf 9060679720)))) (node (node (node (node (lf 1106053) (lf 13690830859) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 116560447045686) (lf 53328528793629) (lf 53328528793629)) (node (lf 110514274869385) (lf 7453151215494289850380) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723467824) (lf 1044946177512521798) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 1053944574903140410) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 7674728321559367811092) (lf 14966989007) (lf 14966989007)) (lf 3227913)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 1053952272021405768) (lf 12416491669) (lf 12416491669)) (node (lf 1108003719927611542) (lf 7674728324857902694426) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162439)) (node (node (lf 828746454143238280) (lf 112158239719464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 127554489901094) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 114360350015526) (lf 125909249589412) (lf 125909249589412)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 8486466144289054965814) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 6125039685380314759180) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 15570960464) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 8633995044390051610648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350157) (lf 13690994764) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461298454544) (lf 87970996813846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227925)) (node (node (lf 10537345173) (lf 963856090218020892) (lf 10537345173) (lf 10537345173)) (node (lf 105015777091751) (lf 1053954471044661324) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410617757850) (lf 7305703374689027883040) (lf 120410617757850) (lf 120410617757850)) (lf 3244369)) (node (node (lf 120409073901723) (lf 8053981224) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115941660810297348) (lf 1044912088490803208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 122057199960106) (lf 131407143526599) (lf 131407143526599)) (lf 117656804573195))) (node (node (node (lf 13221666949) (lf 1053952273028038728) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 12483035194) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 127555697999884) (lf 1679437) (lf 1679437)) (lf 16577781943)) (node (node (lf 1433759) (lf 774704900767809564) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1044939577221431318) (lf 14295916691) (lf 14295916691)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 1053936877918584872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665770) (lf 116556286525524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556818464) (lf 7674755349754201849888) (lf 193520556818464) (lf 193520556818464)) (lf 3375457)) (node (node (lf 10478020867438799962132) (lf 119858310889516) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125908377182341) (lf 7231862342004387381256) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108541542600) (lf 13154844740) (lf 128108541542600) (lf 128108541542600)) (lf 10470088732))) (node (node (node (lf 84122371432581) (lf 702645107438092312) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 954865383100809274) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260748) (lf 6125039689778361270292) (lf 114362968260748) (lf 114362968260748)) (lf 1827007)) (node (node (lf 10805715085) (lf 7527091322972686172188) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 7010483408616565243930) (lf 117112082825364) (lf 117112082825364)) (lf 3244337)) (node (node (lf 18143619768341) (lf 13690830888) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325103) (lf 128650914381920) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 96768029491236) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 4228112411) (lf 1053936877919010860) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 7674728314962298044424) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071985919098699946) (lf 15570812990) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 11543863340)))) (node (node (node (node (lf 1597573) (lf 14228217940) (lf 1597573) (lf 1597573)) (node (lf 10625473221738958618640) (lf 125356540198966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 128107132035269) (lf 7231799293808627335180) (lf 128107132035269) (lf 128107132035269)) (node (lf 974947) (lf 1044949476047454278) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 837753101628162072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 116561655005256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 8781541973183208931348) (lf 16040714443) (lf 16040714443)) (lf 3244301)) (node (node (lf 945840594210685075) (lf 128653330300956) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1343636) (lf 954875279242330188) (lf 1343636) (lf 1343636)) (node (lf 52232909840411) (lf 7674755346455666966554) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 50031738724379) (lf 1026938369496236072) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128323) (lf 12751691838) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219142) (lf 828759099868315690) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 15704612970) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 100063611977782) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 87970325725196) (lf 120410416455883) (lf 120410416455883)) (node (lf 958549) (lf 130856782774366) (lf 958549) (lf 958549))) (node (node (lf 81605370723245044590002182) (lf 954846691940007960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316686594672459788) (lf 13691125836) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912791199888) (lf 90170020102166) (lf 114912791199888) (lf 114912791199888)) (lf 3227927)) (node (node (lf 14295441557) (lf 1053928081825988636) (lf 14295441557) (lf 14295441557)) (node (lf 105015642742935) (lf 963886876006727764) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 127555698163744) (lf 53332690001999) (lf 53332690001999)) (lf 3424597)) (node (node (lf 8043618172539944263818) (lf 819749698234925100) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 5682272789415183171592) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 12349472816) (lf 135805726941351) (lf 135805726941351)) (lf 774702708119928856))) (node (node (node (lf 73735) (lf 116557293027412) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 12483166266) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 114358605185036) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161204)) (node (node (lf 1187857) (lf 85768349745180) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 14362280022) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 108861718052886) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 100615985504407) (lf 100063611633704) (lf 100615985504407) (lf 100615985504407)) (node (lf 12752216218) (lf 117655798022230) (lf 12752216218) (lf 12752216218)) (node (lf 6913040483) (lf 8781587015776552484896) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 86322065875085) (lf 128654404042796) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 7305658325498614562824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 13557497930) (lf 61030076604459) (lf 61030076604459)) (lf 918820095219302428))) (node (node (node (lf 900799099506311300) (lf 7895909108658213191704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333088032240467976) (lf 963872582892437562) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 7674566191972782178324) (lf 5436465227) (lf 5436465227)) (lf 16040845503)) (node (node (lf 11879456905) (lf 819740902141902876) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 128658296356966) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 87971265249306) (lf 52232641372183) (lf 52232641372183)) (lf 3391803)) (node (node (lf 1261025489527685140) (lf 786472) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 860289795624386718) (lf 125352379547748) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 6375858207) (lf 1035922480349102124) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1044943974328483848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929839) (lf 1044943978355015748) (lf 62129856929839) (lf 62129856929839)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 1053944576715079738) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 7822257256844736544822) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1044949471886704648) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 1044949475913236548) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 837753097467265048) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 981886981401952314) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 7305703368091958116372) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 1204243) (lf 8633913981795782049820) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 983152) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631447) (lf 93468823470106) (lf 122609976631447) (lf 122609976631447)) (lf 3309885)) (node (node (lf 101715094462601) (lf 983080) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277955) (lf 720652914447876108) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 1044931881713664038) (lf 128108474425541) (lf 128108474425541)) (lf 3506545))) (node (node (node (lf 1335435) (lf 1106016) (lf 1335435) (lf 1335435)) (node (lf 88521290514584) (lf 8486403093894271664182) (lf 88521290514584) (lf 88521290514584)) (node (lf 936859236700815496) (lf 6125012663782550487052) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007667) (lf 8191291228506517274698) (lf 1007667) (lf 1007667))) (node (node (lf 112711552868493) (lf 125354526933016) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 126457259802696) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 1071984264596013076) (lf 62127843434569) (lf 62127843434569)) (lf 3211535)) (node (node (lf 10182728842672787832836) (lf 8412634117704157593628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 8486484170782192386124) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 130852219371546) (lf 122610245066955) (lf 122610245066955)) (lf 3244363)) (node (node (lf 102815008792731) (lf 125351037239336) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 14899175518) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1044942877098541098) (lf 128108608643239) (lf 128108608643239)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1138808) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 1053942376416755766) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509461699) (lf 7453250294686092181516) (lf 129206509461699) (lf 129206509461699)) (lf 7986798679)) (node (node (lf 1695889) (lf 1026904284635856920) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 125358553464916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1044928582104989718) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 7822122132367603810436) (lf 1035913684256079900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986675685179542) (lf 1026937269984690260) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245099679) (lf 7674728328156437577760) (lf 122610245099679) (lf 122610245099679)) (lf 3359067)) (node (node (lf 18143888236557) (lf 8633913990591875072044) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 1044917586049024008) (lf 112713432342661) (lf 112713432342661)) (node (lf 8781695141208057757862) (lf 7674737344151785357360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 918817896196046872))) (node (node (node (lf 1237127) (lf 125353386082400) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8633995063081749282874) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1071984264059142156) (lf 114912724082885) (lf 114912724082885)) (lf 1007677)) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 14630649946) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304852) (lf 114359276273686) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195179)) (node (node (lf 118209782210711) (lf 981886979388424232) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 119854821277786) (lf 4094009373) (lf 4094009373)) (node (lf 6913024035) (lf 828753601907441700) (lf 6913024035) (lf 6913024035)) (lf 3506533)) (node (node (lf 87971467526284) (lf 8633995055385167888428) (lf 87971467526284) (lf 87971467526284)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 1900728) (lf 131407411962027) (lf 131407411962027)) (lf 1105960)))) (node (node (node (node (lf 548883) (lf 13422362635) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 837769594302578742) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142154308) (lf 1071984263790706696) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856716849) (lf 7674755370644922777670) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 8634103149472806371386) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 12349243412) (lf 7449862223) (lf 7449862223)) (lf 3514795)) (node (node (lf 5570224147) (lf 112160655638556) (lf 5570224147) (lf 5570224147)) (node (lf 11879678096) (lf 1053952271081799752) (lf 11879678096) (lf 11879678096)) (node (lf 1108007568553951430) (lf 936849887898239002) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178821)) (node (node (lf 101715631349897) (lf 112156629106728) (lf 101715631349897) (lf 101715631349897)) (node (lf 13624729795) (lf 10738425888) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 1044942876830105638) (lf 127558718603460) (lf 127558718603460)) (lf 3506547))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8043744286519220420662) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 7453178237092054122508) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 111830139851395718072385586) (lf 130855440597066) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 10201530392) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 8781343815899115896854) (lf 62128917192777) (lf 62128917192777)) (lf 3326223)) (node (node (lf 10537312403) (lf 8486457122796149047324) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 112158239883340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 93469226123296) (lf 122060489244874) (lf 122060489244874)) (lf 3490125)) (node (node (lf 120409073885339) (lf 125352379449384) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 7453115184498247565320) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805324288199) (lf 111062083518506) (lf 135805324288199) (lf 135805324288199)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 981894678989979720) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 116560715481146) (lf 15369281699) (lf 15369281699)) (node (lf 8634004080183119200394) (lf 1044931879968833548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023639)) (node (node (lf 1302663) (lf 1035911485232824344) (lf 1302663) (lf 1302663)) (node (lf 96768634421388) (lf 14228062292) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430150867) (lf 12349259798) (lf 14430150867) (lf 14430150867)) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 954857684640038952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 1026937271326900308) (lf 1531963) (lf 1531963)) (node (lf 1004422578034032798) (lf 108862389141536) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490139)) (node (node (lf 18143888187405) (lf 112161729380396) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 87970057289736) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608659657) (lf 122057602613296) (lf 128108608659657) (lf 128108608659657)) (lf 1053925885017407512))) (node (node (node (lf 79790579942186610048679940) (lf 125352379449351) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 8412670162993851039802) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968260804) (lf 6125012668180596998164) (lf 114362968260804) (lf 114362968260804)) (lf 2023615)) (node (node (lf 5436088337) (lf 774704905331245084) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 15704342624) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 130851950936086) (lf 14295908548) (lf 14295908548)) (lf 3391789)) (node (node (lf 7896026205551489900678) (lf 1053944574500093992) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732412989545260630046) (lf 119854821408858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 93469494558756) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 4228128799) (lf 963864886311043116) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 127555697967112) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139946) (lf 7674737351848366751806) (lf 130857656139946) (lf 130857656139946)) (lf 11543085063)))) (node (node (node (node (lf 1138821) (lf 14227767303) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 117659958689846) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 7674512144379207122956) (lf 128107132035271) (lf 128107132035271)) (node (lf 958563) (lf 8781560015069509140550) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 7379535382582227583000) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 1053944575440011322) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 107762072190996) (lf 16040730831) (lf 16040730831)) (lf 3293449)) (node (node (lf 10403111059) (lf 10469769244) (lf 10403111059) (lf 10403111059)) (node (lf 1507492) (lf 109959216758856) (lf 1507492) (lf 1507492)) (node (lf 1108007568553853078) (lf 7453376403172240179226) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211591)) (node (node (lf 828750302635278472) (lf 116554675683368) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 882802292242808880) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 122056931524646) (lf 127558718357668) (lf 127558718357668)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 15704342535) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 963870383332311094) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7231844329804901122060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16510632146) (lf 130855843250256) (lf 16510632146) (lf 16510632146))) (node (node (lf 7527046286980775231620) (lf 918817894920978456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316686594672508964) (lf 125358016593996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912858317001) (lf 8191075027137100775446) (lf 114912858317001) (lf 114912858317001)) (lf 3293461)) (node (node (lf 117108525703317) (lf 981870488190664732) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 112158240014412) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 96767761055776) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342673)) (node (node (lf 120409073868947) (lf 100067101294636) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 6493920521460625080328) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 15570649130) (lf 131407143526567) (lf 131407143526567)) (lf 9060483083))) (node (node (node (lf 13221798021) (lf 1053952273296474184) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 125356808634426) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 7674737324360576057356) (lf 44535388921925) (lf 44535388921925)) (lf 16577650871)) (node (node (lf 1695903) (lf 837755296490520604) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 7453367393773962166294) (lf 14698602707) (lf 14698602707)) (lf 3244321)) (node (node (lf 87421443301523) (lf 94566053412904) (lf 87421443301523) (lf 87421443301523)) (node (lf 94905178115550791936065562) (lf 981902374027870294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457250336) (lf 111061412429856) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408225)) (node (node (lf 10478020867438799912972) (lf 11543511084) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8412670172896167502018) (lf 90169080578056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638249672) (lf 127556503666756) (lf 15638249672) (lf 15638249672)) (lf 10469212171))) (node (node (node (lf 110511187370117) (lf 6346382606463792283672) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 954865383637680186) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 6493974571253223391252) (lf 112713499443340) (lf 112713499443340)) (lf 16577847519)) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (node (lf 14295793812) (lf 7231844337501482516506) (lf 14295793812) (lf 14295793812)) (lf 3309873)) (node (node (lf 13745439023113) (lf 14227767336) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 8053981280) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 1044931881579446308) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 6375596059) (lf 94566053838892) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 107761266884616) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 130854635290686) (lf 1957999) (lf 1957999)) (lf 900814492802809900)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 126456051843126) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912455598217) (lf 7453160222693544607756) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 15570878534) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 109961363914776) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913991695816810634) (lf 117661166649416) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 7674755343157132083220) (lf 14966972615) (lf 14966972615)) (lf 3260685)) (node (node (lf 1220629) (lf 10469900316) (lf 1220629) (lf 1220629)) (node (lf 12349374612) (lf 8043744298613848326220) (lf 12349374612) (lf 12349374612)) (node (lf 12765696389844703002698) (lf 111061009776666) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 117655797940264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150531) (lf 13154345028) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219110) (lf 96768432144426) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1106032) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 8486529194683838267446) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 90169349013516) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023543) (lf 15973810286) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 8412679151501408124952) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 13691191372) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791167120) (lf 91269531746326) (lf 114912791167120) (lf 114912791167120)) (lf 3277079)) (node (node (lf 10537312389) (lf 85769960816668) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 963886876543598676) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001951) (lf 7305766425083811184672) (lf 53332690001951) (lf 53332690001951)) (lf 3473749)) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 5903633718300100444168) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 127555698294832) (lf 131407143297191) (lf 131407143297191)) (lf 837753102903230488))) (node (node (node (lf 188423) (lf 116557561659476) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 12483231802) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 1044949472155140108) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 25233924212)) (node (node (lf 1140957193) (lf 1026906483658653724) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 14630518874) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1044943975268007958) (lf 14698569875) (lf 14698569875)) (lf 3309863)) (node (node (lf 118208171548823) (lf 12482723880) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466155389082) (lf 1026938370838528086) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 122056528871456) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 720662262378037388) (lf 11543642156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 91268592222216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000575549514) (lf 127556906319946) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 1026906483658555403))) (node (node (node (lf 900803497552822404) (lf 8412417942723020161048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1333091880732491784) (lf 981886979791339578) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 87970862596116) (lf 5436465223) (lf 5436465223)) (lf 135255903944894)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 15435956326) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 8191075029336124031002) (lf 65426780905495) (lf 65426780905495)) (lf 3440955)) (node (node (lf 84122774184073) (lf 15301640232) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 1053968764695822438) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105732) (lf 15570599972) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408241)) (node (node (lf 10805829787) (lf 1053936878858616876) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 7674755336560062316552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856897071) (lf 8781541999571487998020) (lf 62129856897071) (lf 62129856897071)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 155659) (lf 102263910498362) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 8043618185729653817398) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 122054918258696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 15570862148) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 10200875032) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 1026922976333529146) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 96766955749396) (lf 7449731147) (lf 7449731147)) (lf 3260675)) (node (node (lf 1543675923) (lf 837755300114546716) (lf 1543675923) (lf 1543675923)) (node (lf 11879694508) (lf 918844283200045128) (lf 11879694508) (lf 11879694508)) (node (lf 118211661586583) (lf 8191120065332397817882) (lf 118211661586583) (lf 118211661586583)) (lf 3309887)) (node (node (lf 88520954912905) (lf 1035937872303685672) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624713411) (lf 127552745070604) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 12349390886) (lf 128108474425509) (lf 128108474425509)) (lf 3359091))) (node (node (node (lf 1597579) (lf 15301640199) (lf 1597579) (lf 1597579)) (node (lf 88521290514576) (lf 900819989085880374) (lf 88521290514576) (lf 88521290514576)) (node (lf 8560226109437932765320) (lf 6272586616372495335436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811091) (lf 1044949476315889738) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 128656283091016) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750395977) (lf 5903651740395191353366) (lf 53331750395977) (lf 53331750395977)) (lf 3244303)) (node (node (lf 86321931657363) (lf 8486421093999130017820) (lf 86321931657363) (lf 86321931657363)) (node (lf 65425170161687) (lf 8634058123372137234508) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 90170691190816) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 120407194837147) (lf 7516979240) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 1900667) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 7674737340853250474026) (lf 135805726957799) (lf 135805726957799)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 918844284206678088) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 100063612108854) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 93467883945996) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647)) (node (node (lf 1302667) (lf 83570937561112) (lf 1302667) (lf 1302667)) (node (lf 96768634470564) (lf 126458065109076) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933395) (lf 96767089967126) (lf 5704933395) (lf 5704933395)) (lf 3195163)) (node (node (lf 1237015) (lf 85769960947740) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 1053958868151566420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967070879) (lf 107762877497376) (lf 14967070879) (lf 14967070879)) (lf 3391835)) (node (node (lf 33537319477275) (lf 837764096207568940) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377215173) (lf 5903651732698609958920) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 108863462883376) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 963853892201398296))) (node (node (node (lf 1368199) (lf 126452897726560) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 918836586618650682) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 6493929535256949604372) (lf 114912724082829) (lf 114912724082829)) (lf 208915397509180)) (node (node (lf 3288473609) (lf 8412490002516081475612) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 14630715482) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 1044949472826228758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 102261024309288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1423171021246398492) (lf 1026940569861783642) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15504023779) (lf 7305658340891777351716) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 1302559) (lf 918828890037256236) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 96766150443016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 15973417070) (lf 131407411765419) (lf 131407411765419)) (lf 327691)))) (node (node (node (node (lf 548899) (lf 13690830855) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142137864) (lf 6124985642184786214924) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 202317723713616) (lf 111063962566726) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1400971) (lf 7379472332187444281368) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1026922977675739194) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7305793440084505690132) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 109959216627784) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 127555698114586) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195205)) (node (node (lf 720660063086346376) (lf 1053954470104891432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161600707) (lf 792724801734443046) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 108862791794726) (lf 127558718603428) (lf 127558718603428)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 15435874311) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 963870382258569270) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7674539165976971395084) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 1044957172897398858) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 7896107267041817853976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350181) (lf 117661435084876) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 6493974572352735019030) (lf 62128917192721) (lf 62128917192721)) (lf 3178773)) (node (node (lf 117108525670547) (lf 954848890963263516) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1026932873280389196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 1044928582776078368) (lf 122060489244826) (lf 122060489244826)) (lf 3178833)) (node (node (lf 102815008776339) (lf 126451891093544) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 7674476113383164837896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 114360618450986) (lf 135805324288167) (lf 135805324288167)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 981894679258415176) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 117660227125306) (lf 11611185285) (lf 11611185285)) (node (lf 8634058123378647646346) (lf 936849886958714892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023607)) (node (node (lf 1433735) (lf 1053925883742339096) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 127555698081814) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 963864884028997672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 1035944470581657684) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332689952801) (lf 8191246169420499304480) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 33537319477269) (lf 116559775957036) (lf 33537319477269) (lf 33537319477269)) (node (lf 117111747289221) (lf 1044923083607244808) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542600) (lf 15570698288) (lf 128108541542600) (lf 128108541542600)) (lf 83571944390680))) (node (node (node (lf 79791760533807327459983364) (lf 125352379449355) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8486457139288823463994) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 7231817312605183361044) (lf 936861435992506508) (lf 936861435992506508)) (lf 1958111)) (node (node (lf 5436219409) (lf 774704905868115996) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 917600) (lf 12819226795) (lf 12819226795)) (node (lf 14295908500) (lf 1071984264730230806) (lf 14295908500) (lf 14295908500)) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 102262634922024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911309471) (lf 125352379449440) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 1044928583044513828) (lf 15772475619) (lf 15772475619)) (lf 3457383)) (node (node (lf 6375612447) (lf 8634058105779951190060) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 104462731952136) (lf 118211393167559) (lf 118211393167559)) (node (lf 130857655943338) (lf 1044943977952362558) (lf 130857655943338) (lf 130857655943338)) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 119858981978166) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912455614601) (lf 81373255860236) (lf 114912455614601) (lf 114912455614601)) (node (lf 958547) (lf 114362497499206) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 7822257240352062128152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 102262635364410) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 1044942875622146068) (lf 13893198023) (lf 13893198023)) (lf 3178765)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 1507476) (lf 8412670172889455689804) (lf 1507476) (lf 1507476)) (node (lf 9076798001593970114710) (lf 108861986488346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227975)) (node (node (lf 828750302635262088) (lf 116555749425192) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8338874188302428700867) (lf 11812167728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 15570616358) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 15704580202) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 963870383869182006) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 7453205258689818394636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 1071984268622544976) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 8412670144302153367576) (lf 385041) (lf 385041)) (node (lf 11068316686594672508940) (lf 126457528238156) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724066449) (lf 1044923084546768918) (lf 114912724066449) (lf 114912724066449)) (lf 3162391)) (node (node (lf 10268876933) (lf 981870488727535644) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 963886874932985940) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1044931881311010848) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 6862900449933387776138) (lf 8043600165833586163756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 81372987424776) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 130853293113386) (lf 127008828350631) (lf 127008828350631)) (lf 128652189450247))) (node (node (node (lf 7231862348606289805445) (lf 112159515148364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 108861046964236) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161204)) (node (node (lf 1695919) (lf 10469310492) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 7674728322658879438870) (lf 14430134467) (lf 14430134467)) (lf 3309861)) (node (node (lf 100615582834835) (lf 12214255656) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911211163) (lf 981902374564741206) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 114359947362336) (lf 193520556703776) (lf 193520556703776)) (lf 3440993)) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (node (lf 7822338331541218279556) (lf 1044925282630533128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638233288) (lf 936857586492899398) (lf 15638233288) (lf 15638233288)) (lf 10470121500))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 963872581281824826) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968211596) (lf 7231844334202947633172) (lf 114362968211596) (lf 114362968211596)) (lf 16577847487)) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 15301738596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 7305631313796454940698) (lf 1761367) (lf 1761367)) (lf 3359031)) (node (node (lf 18143619768329) (lf 14362001448) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 1035953266674679908) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 127555698196516) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 4228112407) (lf 1026915281094344748) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 1044942874816839688) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 7674737355146901635140) (lf 62129856929895) (lf 62129856929895)) (lf 1053936879865249836)))) (node (node (node (node (lf 1335431) (lf 14362001419) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 128655075131446) (lf 88521357631641) (lf 88521357631641)) (node (lf 128106595131529) (lf 7674521151578461880332) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 130855172161606) (lf 974899) (lf 974899))) (node (node (lf 112709673787525) (lf 112160387203096) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 119860189937736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 111060607123476) (lf 16040714439) (lf 16040714439)) (lf 3293453)) (node (node (lf 46731190509587) (lf 10469965852) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 963882476886474828) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 114359544709146) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457353)) (node (node (lf 85232590831888008332066826) (lf 119853210615848) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 13288562758) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 1044931881982099498) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 983047) (lf 4630683653) (lf 4630683653)) (node (lf 1017906985415508131) (lf 1026920778652483638) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 120410282221763) (lf 1044925282898968588) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495)) (node (node (lf 1187975) (lf 963853891194765336) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912656949392) (lf 1044926383081701398) (lf 114912656949392) (lf 114912656949392)) (lf 3293463)) (node (node (lf 117108525670533) (lf 8486529180390187106332) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 8634058127770183745620) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913148743045081579550) (lf 7674701306558673305632) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490133)) (node (node (lf 8043618172539877081226) (lf 7822257251347178405932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 6124994647185017716744) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 1071957878195994672) (lf 135805189808295) (lf 135805189808295)) (lf 10200743943))) (node (node (node (lf 319495) (lf 117656804655190) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 7822338323837052616762) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 122055186694156) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1007723)) (node (node (lf 2214731789) (lf 1053928081825529884) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 7674755344256643710998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408169)) (node (node (lf 118209782161559) (lf 918836583665713192) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550750362) (lf 1035945570093285462) (lf 12550750362) (lf 12550750362)) (node (lf 6778806307) (lf 15570567200) (lf 6778806307) (lf 6778806307)) (lf 3391845)) (node (node (lf 87971467575444) (lf 11543707692) (lf 87971467575444) (lf 87971467575444)) (node (lf 8412670172896167501956) (lf 1044926382142177288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355992209000575549482) (lf 13960151120) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 85771236081692))) (node (node (node (lf 900803498022609030) (lf 702645112269930520) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1400875) (lf 8412697184591615311930) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1044923084412551188) (lf 6376005711) (lf 6376005711)) (lf 3162371)) (node (node (lf 11879587985) (lf 7822257242551085383708) (lf 11879587985) (lf 11879587985)) (node (lf 62125695639569) (lf 15436021862) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248672278) (lf 8781370839695903424538) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506491)) (node (node (lf 101715094462613) (lf 15435874344) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 128650914431082) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105700) (lf 828759099599880230) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441009)) (node (node (lf 10805829783) (lf 94566053969964) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 111059801817096) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503516619794991923246) (lf 111063828348996) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p30420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c40218ef69dcf198478e4eaf811e3aba754c08f1d513aae0478eaa8897024422540b5811602d2059c08b0165099e0338266889b0244226444f8122113a135c06704d509a6033826884db019c13642a1811e0a8214cc08f05310a6e047829a853b023c14e4e5f811e397a14fc08f053d0fee03483fa82cf01940b3416d80ca05b20b7c06502dd01fe031807e8163022c05840af811602ba0b5c06502d505a6032816880f7018c03d4e4f811a393a0dcc08d037106de04681b6837b02340de43fd80d20ff21ffc06907fd0fe603483f89ce305fc7384e87871a3a1a73bc0471ced39f607e8e7c84df019c13746d58daa086a731c06503fe060c0b347278aea00ba383c60505ed1ac607386b11cc51afe35f836d8e0e0db2200c06908011c1e3a887068e131c243934e95808e3a52362c79d0d891b7616980e11dce0aa436e4f33820e05cc0a64f3180560f72797c23304ad3cb61f985129cc3023c73046a980c6011c03d40bb8d5202ea73fc0471cfd3cae081849101b13ca6261871a9e4f124c06c4b1d89f62c72344c68901353c9630684b09e471c4c3474f1985b23b9a782c7150e471e7c3914f01811e0b9406c4ef581763c040a7445181221142777c03101353bb623d805b070610241f346a78d4e02ea397c72f09611a9e353869300e11ab635680ba89670c4c1a143278a9e12ca190c32706421c6a351c6a301751e263d287890c591b7604b8f190db91bce34986f284bf05dc072827505a6097a770c34906851a5606980cd1dc1097e02d86950ea21b7412f800b00063bb234ac05b0d2a1afc782421d81763bbc10e4eeb802202ec77a86828e231e3c3884e71821e3baa38ec7090e391a2634480ba8d4b1a9405d44b3817612cc73886a29e4300cc02d80e5038601bc358c6b102493bf61198efc9e3f1a4c34d428386a20a0a78ec4c90a72147a78ac0671e293c6e04382828df71e9437d47358e6a1c2435046e98dd23c663a8869e9e2f090418d46598cb2199c3c987a50f451b863c186e080f3030406680788cb718dc262865a8d1b1a3439f4f1585ce3b82789c4bf0aa51d1e3d287468f2b1e5c3ca46ab8d5602ea788c11d062d1ce63d287389e1f04cc18b46b18d621e7c3484f0d892a0362340c0f10d013bae032820b066a059a349c78f0d25398e02f8275006601b234cc79f0d311c6e31686671cc61e1a372c62d1dd61d7236dc6db0db31e7c37246898d461e7434b46818116010c05740058db21b7434086890d1e1c6c0024f0b8d4e02ea002c00500e13c2605d83e70d4e1c5e3c787169e0f042c37a4f0580da00040a64e7d808e39f2181c303017501e602280789e07123c06c46f58dea02ea35dc78f0d753c0635d878f0d4d1bd635486bd02990c0e35583030d121bd2002c00507cd1ade3ce86b69dff017401a80e502ee3b9603680bb1dca1a3a77ec2f300ce0ccc13346cb8ef61b2a77dc1f102993be63ce86d89def018c03c46c78f3e1b1a389c79d0e253bd63cf86a49de703ac778c21b01763bbe77286d0837702340dd4eed829a01b435b879d0d1d3bae3d787869dd3023c7744e8581223a123b9c7a50ee53ba6177829c837f02340df4ee78462097a0dfc115037d3b963ce86a29dc7019c1798ee18466099a03ec06300f91e0603382f3046609a2345c68b0f011076024841c9dbf128c2364edd811a06fa76dc4ad1d453b661e084ec9daf08ec31a465b89ca1cfc32d868d8d1a1e6a76ac2150aa53b4e0af83449da3028c23b4ecf8c7e195a0e9c19b03a53b3611081e49d9712b42064ec9846e00ba763c5530c76130c3ab873b09c93b1611a804d04ad3b0e266814109dd1bde3d786f69d8312ac75fc25d1b253af62668ebb826a13ba75cc13b062d3ade0a4832c8f171e2c31646cd8d9a1cee3cb873a8d871a3436146ff8e9a1d6c37f4eb58e6e1d163d787449d67147c31687490f2e1e2a3a0c7af0e813ac6014802b0af13abe11e82f105353ab6324814909fd3aae17782989d530bb414d4ea7879a11b2752c44308d93a8e32b8ea18aa212fe3ca87970ead12e625c80c5097d3a7e31d84c309c53a7600b802b07ad3a6e11a835e9d330d6c1af8e97811e08d4177829a9d2b018c07d80788a2b0e3428a4e938122125c1c684509d230304062854d0c9a144a285c49d041a142c2a64e8f8e321af63bd86bc8b5b168c2d686349d1b032c068802e9d1718e42c18e898cce1d843cb87a6846f08dc31a4e8780d2125c1fc4e8589321142741c11309bd3a0631786330a2139fe07c8063031a01e2115c10f0289089611580c1044939f6031842100f539ee24984bc9cf30c2c06982269cef018c07d807a9ceb018c20f807a9ce703fc1854e718f3a1cba737c129049200ba736c64b0b9d145604884970895143e28a86310a1d107603180fd083a01ea735c4d709b20c54734c255049a00ba733c51d1ccb199c3a28e638f5e1e82730c2f10539397e11c82989cbb18dc32c857f1cb71e4c3afc7a50ebd1bbe33386ef0f061ea272cc631040a081c1a14e578c0e170272ac6610862148a729c1130232077a728c6370c82196a727c1190371393631986310b8e170417a82668cbb18dc32e4e4b8c6e190c32d4e49923a0d8c52d4e4786ca2772722c4d109a600ba137c23905da09ba721c6610a72132428e4e4184ba09e232bc6370cad38fe25484ad1659) (ReplayFast.packedGroup 6 0x1e4c32e50498cc64102816c08b011e40b2823c6431cb94116045808d0282078a796c6511e59410e32190418c6e196281fc6430cb540f6218851ca073024404690389d6f192475b503b898a139281cc4cf0a6540de2d08634a06b1a2c30750338f0e1d8c2be5031811e40be04582c9017a0c2a816c251059540ae2ae857ea03b12f42394f1f8122023480e4783806201bc78f8782a0531a342725027811602340f14f939f261c12812cfbd09c5408e31b86570f2640863af87290c4215fa80fc1c91875407626a85430a69406e176823904d1406602780b2a02f08f431a50158c6a08f41af50139c8614e43a387550aa540461198268a01f3c1421c500d871213341ee85cd07ad402e04484850d45402616f81fb1e15141e283838f0801401e07a82bf016540161038357036d400e11a8298a00300ac7f18e4502893bbe07c8eee9fff157472e4ffd8b063fee72d865687d70fac017433180ca0cc27fcc4d51f313fde2ae85809feb3fa406c8ff3811a0d7a608c45708aa30427f8c6111fdf1a2c3cc433180d2143a194c3290c3e0cc27f6c2a9012e1ba478d46cb8bb610da34ec6cb0d3a02620cec1f1021606727f5c7590f453fa604782ef01b13f9e17982669deb017477a4fe580aa00ba7f1c5711fc3194c31a4fdf81ae0314134801900f53f76102811502dd3f6e24e83fe9f8b125c7e24fd9840e0d5c186c2ef06f50c1e18680c3060d3f5e05681e49fab1d8c7e9c55b0afd3f4626184e49f9f13542974fcd822206da7e5c4cf1db13f2626784ec9f8f03dc25d4fc5871a0fea3bac75b0ee90f7e080822887ab0f5400d83de9f871e1c34586129f83013c2348fbf870e0f5a7dec73f0f453eee26784ee9f731ce43af857d0c4e138a7dbc4cf09e53ed6128831a9f6706b40f14fb18caa145a7d7c65506853eb626684f09f570f1c27a4fa98f0e1dc42f04fa7899a13ba7d2c3cd0b253e8e32a815f06853e86148835e9f3f15a42f54f9d888614b2367c6cf0f453e6e3aa85509f3306b429744bf897e195a7cbc56d005d3e5639f879b0cad3e4e39d84e49f231e4c32b4f8f8ada15ac0174f8d89ca138c08e839903ca11dc7c5c2110946155a7c4c4cf0a593e1e0a0831a9f0b0a442f64f838e561d2a7c0c23505353dfe04480871ee53df632b8f7b8f2a1dd27bcc4ab08bd3dde7738f750e911bf61aa86fd1eeb1e5432b4f738aba17827b8c4c50a453dbe326867c9edb022c07980d88da7086c36980969ed7013c0584f698202089a7b3c6990e293c8e1f38f2300e13c9e10181011e4d3d9601c805d01be3d943c786b78d6e1a5a7b2c1cd012d1aae2b785ea86db0b541b686aa9a87038422c803d0d1130de61b845b1a850ba61748f509ec7010c05845418a823d8626a852c9ebf081408a81b69ebb149c7274e75809239d27adc1f7064a0532712c0e3007a116c04d47a9836e06ec08c852c8db31a6436c87a88e4f15dc3934e119c2211fc2448e0c9c23389423e8e108b7316cc2dc86349eb315e431a4f579e3a07721c8c391071e18d27aac38b07ad3d4e24883fa9ea3040c1854f4f893a10027a6c47f0d453d2e10681669e9303ec77f4f478ad2163277fc0451dfd3d161a881f303393d0e2b785f09e83133476c4f3f86fe0f9279ec10f02dd1b4e34c86d29e770e2c1ed433f867e18d279cc5690be11abe3578124821304240924f378e8a1d4c2a84f3589220fe2008c6bd00213cce07984bc9e570e141eb4f21846e095a357c6b70d5d1cbe351872e9dff062c77b4eef808e3bda73cc37f07cd39be24884009c8f082c3d7c10f02cd1eb61c2841107b51eae2c583da8f53025c00182848f4f03dc23580b287170e2c1c48634830f03e40c380451ded1e963d187590aa11b7604186dc8d13020c344400580c200123d0c1eb1dfd1e7e09b8e6e8507021c141479d82123c823cbc0ff1cf11e3e0f58f328f1701a4795425f83d6097a3c1c0831ddd01c602d807080db016c036406f80b601ba2f0c65f0bc1177e32f85de8bbb197c2ee45218cc2148228ec6610a39160631c8580833b02140ce409b8106026a142c0870509067e042819e834302140d043e780c20f9a04bc083012d10de044843687cb01841f243e980c20fa2130c05f04c1054e02e8152829f01740a7415180ba05420a6c05d029910d604484348133020c04c409d810602723bdc4ab08b913a631d84e889cf18ec27344e58c76139221cc08908710d4e33183528a471984291451f8cc2147a1aac66306a9138e31d84e28eef391c48e45838c72160a2bec6390af915fe31c857e8edb1e5c3c547618f2e1db23a1c7970e851d6e3cb87608e531e943d0470b8f4a1ca2376c7a50dd91a163c786848d671e3c35946a38f3a1a8a33fc79d0cfd1c0638587008de31c2c37846e38e161b8a3acc75b0eb11d363ad874c8e7f1d6c39f472d8eb61cb2390c75b0e411b3e3ad86ce8ee31e0c3bb476f8f061dba395c7830e551c7e3c1871e8ec71e0c3b147038f5e1c0a3b4c7af0ee11d463d787688d0f1d4434346d78ea21b5a3a7c77b0e9d1a0e3cf86828e1f1e7c38746678f5a199a3d1c7ab0ccd1e863d186668f1b1e8433347878f52199a382c7a70ccd18b63c6862c8e071e1c31643678e060d9a343c70506cd004634380108d0b1a1400846838d06004233fc67f00213c6602f8f189df7042c02e8efa9e3b)) (q (ReplayFast.packedGroup 6 0x29341b1890ea1330d8c488501f874e3fda280c4c30a0113f627e901f19f52ebe2048baea10b194c2b385c09fd703ec1854f63981221964328e1c9e472d3c1d38b309d53046484c4ea181e23d8a6fdc23504ad37c6267852e9b2708247e64d8f8c6a0e2c6bdc573005d35e611c8ea8993304642958edc986315d422085ea98170a441634bfd85ce09a2435c04f015d217e31f855b210a195a007c4bb0849000606880bf00ca100c007800110be102425e8ce490bf01940318bc28fd7076405847e9898a138a3e7c793098a1eaa3e3cfeb0aad1b4e06f86d28f571ce427146b189be18d227ec1cd038630c2000c00f09fa1fac0008175081200cc083811d019a02fc033806500c61f3c0c78bfd1b26089c0e090a50d62372a27ec40301a202fc25e87eb001e1024203840300d201944358e0309fa143c29b8f230f563a8432e47ab80ce364c3d590cc89fb003c3f58409080e380c0338d9310d6000408e840301a203343e384fb09fa38c432b854d0f363eec3ac87ab1af609cc2a887e88f8f00043f58175001e102408e806500c6217c3e3865d031e1e6c10887590aad1fae20190a90fd52ebe6fd840b1c35003e0078bfd00d2385a04cc1cd01be0262433c63309e51ed63cc86568f6718042e5409b8562026a3d0c7990cb91c86346865c881b01a403286330c5e145a116c7210819000611690a517fa2ebc6058001216e033405f90bb10cd00065d7800100d2363c0328e171b8e336c23f827505a60c4c6bc90d31a9a153c3da87a0800314dc198806700ca10246c98ce51b964314244805903f213ec3d980e704ea0b4c3518ef50d1e00040364c0b80d243248678c9897fb100c8544baf80d242f46ec84091bbd21ae4328c0a90d3101c70348678a6e0cc40328063179a300c5e1854f09f6217a432c4091c65216e5fe8459175d1ff60d6835a8b93193c851422da1a208b4435806900ce17243fe840921aa216c43390c12186217c32086570f261e643af868b10ca192c2e585f50c1e21a23fec06318121724868822d10d642fc0328063180e2f0c6f884eb10b6219c861885f09fa1ff432b87930ebe219431a485b87c63c8c42f45c9a1a2100c06880bf00c6172442d8bf5080a12f4601485b845a21ac42d83990cba1e4c39c84e88b9308b4868840301a202fc20490d50b92034405f80670f5612f46c990cda19a35ea86ac4070812100c06880bf097a380a869c0cd017e42ea868c22d217e363c034806317f2376418990cd1af1363e03480671b1d433e2048ca0a19b09cc3f450cb8cae1c0c3c850c980c62eda863c211031d21961cc85590b0a15f443240078e321c5c35e8f0b000e053a85ec06317d542ae2b3858e9df318cc317851297d32fa45ef422d81a202fc201822d097a1faa390c7210f3537c606880cd00c613b426684cf0a9a301a3f5c00f00c6300a2aac5d70baa09862b38592845b42fc85e800f08061fac32e879b0eb2155418980e501a2033c05f806700ca42ac25e8ce51b2635ec0bb803504e608b4036868f1df209841858dca84c3019c6c9806519ca0b4c12f8df104c11fae85f90bd001e100c06880bf00ce12f46c983131af609cc3f550c580ca339406680bf02e205dc1148d56a187194485750c18806034405f85c9897a38ca2e2c5c90c5e171285fc00f080642a465050bd801e100c06880bf097a377a3d5c02100261eaa85dc189045131a60bb8c68a173110c2f550b780c601a45fc50b5815a11da605c063181110d61c184348ffb019c0318bdd00ca2f0c32786750c9619e460587fd17dd3c8e32690ae801f2094256883c8007003c0018f228e1f00dc03783b10e1e1a427eac2451fa936067b380988ffb0c943fe4d67829233a25edc06900ce018c5ed8d6704ee3602859c27104e62f9a605c06900c6302c2cc8bf89be301a40328ce51c2e0c942cc8df10cf638d2858ccbb17aa05dc6934cbd997a05dc69450af80d201942668512a15b09d46e650ab81a202fc25e8e30a15302fc06884bc97d309c45f450a7835a077a635c17702f231aa852c0cf017e0c2a69bcd37179d428e033806506e20d1a6b8c27504e635c2850c25106293e6e2b385c68e2341cc7cd4005800a0982350c633047d1a4e1ad82a080e30374242851b0702116421a87250e121a4c38886a100e20ec4122809a875f11ec22a8435075e1c44392509f8ade17ca84ec5b1202134de69b82751a55426e1c3844aa133149c76e50979dae099a7f6c2d11fd9054e0f8810b02a5425626b9093872a18d2848c1db1f99423e21d8540a11b03c403d45e38936178c1ca844ca1171dc43a5508982d20d1a843c06704d2009406c50858f261d7c2be4eb38cc20c3c0cd8eb2a1071334840c6550c6939be2148e6f085941fe022807ca0fb0e9483dc55d0af941e61a48316a0ef13542968fc50a2d41d61d1857ca0e70e947dc506d86ca41b2838c44308e9416e2b3905aa0df1cb43b24fbf8b1e163402a8fbea0db0254835c7870e56118a834c6550a19419e098831aa0cb17dc2b085dca0c702b4164506187720f2c0174f31802e3cc27a1c091011e3d0a82fc2410afd41760908fd0a0b717342c65059848a160a82bc11d09c9335e2ad86390e35307e048808d0a61306e66b8c1f08aa306a66bc45708b2335a82ac4ab0f49414e7f58552a0a31cfc271504f8862390a826c7292097) (ReplayFast.packedGroup 6 0x26148f9884b05fa0c1c55e8841086212ac8e8919d15b644bc26b844f1b91483621884ab233a25da905c72b12e1482626b912e9c872aec262843114422b6429c8e42a40f10bc76f52058c7e17dc7ba877f0c1d3fbe7f78612a407047432d519f87e618d42e38e6b233e0d2a900c6510c6a130426c84d709ca39a408e831aa3ff0bf44bc4f379e6e14728fec4c50cba42ec3c987990e721b8427287e9023a102c18d824104f947ee26b8634a3f312ac8fbc2fd217547568ea81a923e6212c8e8858d0b1e0ef473451f58e8a147a8f9c13d23e3095418d4e438e86390a3c2c7590f0947be25584a7155147b602781e2a3d741842c651e9873240928f3c3cb0b21479617e897aa3c7126422651e187423a7a8efc4d5232d468625185370aa144f62b391a0a18744f472ac2f504cd19fe33f870d07611d2e2188e550e921d2c7ba8771218546861f9913c8e57131421883a1094e138c22e872b0e79462e8d0918aa3bb131428f51db83be078c07980b2a3b3131472a51d7803200b41eb51d5a3423a642c751d38ace3f828e8c56d0ad646fa7fcc5431ff11eae3d5865ca39f190c31f8a1ca19718dc86551cd9d2614328e5c01b01520f4489451c585fa3f0a8dbc2fd05691c8639084e6a34315b48bd47ab8f561e4a8cfc33322f940760458091017a032c80e48539c66357c2a78e3890a300a426f919e909b47148df484b811a00948bd484782023b421e9c4311c4500068e191a107a60f1c1df83cd0282409c18d824d236e46fc1088001108e214c428884d1f4e10c4809884aa343133c86481ad0a6612648d051c99dce14e479b51c78ac217dc2ef47538aa21d4c29051c5819e0a6a100d1ad06b608040ef51c3828213d28e0c4ab1bbd0d76046808f06b946fe01791bd835245ea8ddd1930352464c8d381a502d146e6062854ca36f409c0f281df203206a405f802ea36b08840f280f1031d46ce32b91b18c86190450a51af845207828d6c1df03c603cc11450e58c6243928d5c6610cbe2daa8d4c6610cbe2b8a894d12908e94396872867c945f19043218a2ea34f0dc4327917d068d46961ac8eaf0c69468e845837121cb0d6417890e506b146861e683870899467e2b68634a33b14e479b8e429e0f0174783519b826a13d28ccc4cd09d9465e2e385c3093e0fe28cac1990a45464e1b8835aa3230dc41ac518f8956025422f518d8c66462e74c85929d5b192c6c747438e921d0c7565189870e113a8c3c7430e91461602580aea307059c28b51818ca645fe2b98634a2fb35e41ac51758c6618c48ba5137a26e04441af517b86be0d6c177829aa2f327544e98e4313a145de2538550a2eb098c2e55173899e13b47dd838700a60f628b8c6510c6945be267805500a213ca872d0e5053545b67fd907aa2d7090472e5051a0a241ea8b4c3a520fa41468288764a2cf13145abc4c316ad43962b690e4a2cb0e9c812516380aa0f6a8b0c19904fe0d7a8afc3a71f7145761228e5ca2b703cc057513786be44dc0dc515984fe3dca381c4c30e05451e8a387648ea31d443c851578ab618fc72e4f978b2a163c1e88f96a2ab194c1a251538a5618d28a8c0d30445409631d9024a29f013405a50938726424a8a6c4c109c90ae637782b8a2970134058514981ee02c28a3c73f09d145161ca8578a2873a84166514189ba06d4297513f874e217a7decfbd09d144f632885c0a2770e3424b844ca273108c024842aa26f0dbc1ac51358cbe44ce2ae91319d1215fa897c64d0c69443e06180c5221d44b632885caa257024472284ed09de0e1c097802ea25311442478476a1bb437448b44bf897e154a405c00110151bfe37f83548cb3190432c5127805200ac15080d708a1449606980d5221d448e7c6865ca24300a476e511f895a183a88ec3c32169446e25b80d8a22b008488a511989ae00ba88bc21f01b144560688450a2270e54228508b86e2422a7c6c7930f361ce43ac8f8ca1a7197c865c5610c7e432a845c64f0cf93ea632585670b95185e39f87648c2b3ea430a86170bc2422c2914fa98f1a3ea43a290d2a223192c2e5510f854200b42284f7d8c7e3df4832510d89b200ba885c6330c5e1432884c3c320b5441e1a19105840a04540dc51038732164a880c101097943fe84a8450a1fb0e6427341d58d9e0752819c55b206543ee3b9877d0c1d43e60308688a1ef3a0c31a50f5805e43ce26c86349d6b13147b88eb509c543c626c81631f6143be7dc87928e5f03bc39747538e8a1d4a876c3f3216d3e567ca84e8a1d7007c06782a0a1d30f8c2cd50e79f2a3f42872c2350b25438e25b83c508ed3ea632f8fa8a1c31dd42bf50df85ca0c2a86ec2151149436e3208f74a1b308e417682a0a1af10542e585d080e300d403846dd80be1b721d7c381075d3fb60708feca013017c80445018c8214025d7c4a3175d074e1b181d2813700ec04d486990d23872141c2db05051e760bc879c813300e404c4f6984063da23c7c05d0f1d3aa61048ea8a1ab04cc83c508d808642327aec2091eb93abe2f28eae9cbf0bb472f40038b32000a869c6270a4543460d68530a19f06b41af50cd89561542864c1ad1be143161198266a187186c2f050c1848a3f4a85fc23304d542f62b4858ea177184c7f7865c800b126c17885e70c15000e0018004a16f193426a85430a1942a62a18fcea147))) (q (q (ReplayFast.packedGroup 6 0x277c5818ff9235619345738b05055e0aae31c82ab0e521e3489a877d0ed2184415291c8855f13148b48aab108246f442585f50bee2bfc1f98985048a0bf4815875d0ece1d7c3a286e30efa09e43098259094612ac8968abd0c6615cc2b89015005e066405483c508de3dc2155c2af0efa1d7c3b9902b0556472259ccacd1592273c4ba8245132b265432e49e98e8e1dcc28f91c90a6e17d433e49959cb640aa100c995040227a45768ad10c82130c59bc6570f2627ce3af87392056472c27249e984022bc24cac20116962cdc3208b470aba27a48ae89948403007c59c820121aa04cc18d82411d3206644f98b3f23a927ce5738adb1d962c0a100cb39003e46ec100819913e6461c8ea4b3f8c8646cc6b38793023a1d7c18d8241167d27ce0cc89f31445475650b80211429461e3218d67023a3dde1a58316967f2cfc010902b15ad2cfe8158ae293e72b9c4568adb0a7213143249186840346ec8ea89f306b6080431e8679023a359c59f8a229acf195c3c987391fa213942628ace967f2b9c4568adb0a72359a59cc01f1eee4354099831b04823a640cc8acd1426190c7c8875f0e8e39748158627167e2ce429c851e9eef46ec00f920503323dda902d1bb1d320d2c18a5201862a0c6c099834aa30f05248c3851e9f073e0c22e517da2fa0d028b0d1610a4546f601491bca3ff02a40f251e58eb63f4a8eacfdd02d600a48bd446f885e11ba8e8c55b0f11472e08e8f16a1c312ac3e342af8aba184415382af21c247262ae85dea02b40548bd51a78cbe3a2483d51a38eb640aa388c4ad0e213dde7bb8ac0a33f158432385f7233b09742ce5159834a023487e91591fe946360bf818303bd462e1e0919aa30f461c27f5159814611ba88dc54907de143a88ac49b2126114287ec4b522353cde01684de89cf3cdc2734eb588620e9c3f48eb50e7a06643b8915906bd43961c583d8a19714e42a94f779426228455f874389921d0a79bc73d0ec641ea76fc9d3048a25e24f9d17b06be00a44f947438a721d0c7734ecb8aba15fc77387450eb936661c8840093e700b426f901690a318e489a484d874e1fa430b85828f9f0e9c8284505805a2142000c001003f06b474c8315063604cc8c9834a8003000400f850515911eae31b904c8a0b007c571801f0a0a1f3c4f945058a0a007c5814505803e20dc262801f0a0a212c8e591d10f563a641268199237e00849048ad6803f000400f8d99109a2b026ccc001003e2b0a426c01f0a0a00048e58acd102e273c42591d1159621342c983c3153612b490990ba909b212c8e88e99049a06648df920900422afa00fc505003e2b744e988231096472c8e88ae7109a1eac26084c31e6d21368e58ae515ce212c8e8824d237e47fc9048acf0c823dd43bf86110c2617dc2568ae122122a7a00fc01f13aa1f3e412850523aa212c8e591d1098a2bbc57887ab1d3206640d4858b1cd247949048ad10c823dd43a4877f1ee2481c309401f803e1314282884b2396277c3f791d10f9e3a643d5c59307321eaa3e7c7ef13be13140cc81a9004227449048e690636076c89140218c823dda00fc4c50c76197c282884b0f9e007c394878d0f461e4c3a2873f09ca047418d8e990b0e19740cc81a910823b9c8728e68803f141442591cb1b32007c010806700d2172488a883d10821fec426864306b2195c33887931f521ce441887e9240a0e6476f4d998a0a1f3c262884b239600048e890cb06b63a648bd86730cda0c5418d8d990b2600b4738873d07320f0c428850f0e3e1eac55583e11d962c12865c1a921960664262865d22461e4c0ed874706363dc4773858b1cd210bc23684a324122b648fb8976a197066458290cb078644242c98aff130a39a42fb82fd0c221df43a38ee721cb482456d50cb83322aac25691c915b644bc26b8e69063636640ed873d0d16184c15982af18793666262831b0b26047487e47cf898a197c42591cb23aa007c010806500ce01a42e4884d06b219c42e2883d108220c43fd85f7219633bc1918d988a0b1414576850500022b0c2828add0a0a1f3c559503fa07e28623e7d20f0a0a2bbc8f9884b104a47443e74e4389ae39a23e7c4310cba3df43c98aeb0e721d1c32587e923b218d41cc819923191d2e262874a8a0b483c2828b0113b62ae48fc89808a0b483c72185050f9e2ac279bd12f159d1f3e4e9868da3f225e2282ce43241e00042828aad0002273c8fc89748a0b390c9078505139a10c426284ab1e6e14dc3e7919d1efa47cc42589d10fde26d44ec91d11c961a3490047cfa326468c0cc83991d6914169078e43233e47cc425897310220bf48e8918b142243548d38371237644bc28290e50cba0e643e7518b909647cc40891d10c86392c7ba87930e921dfc39c86110fd217dc1cc8ab7231648040cc8ee7155d467e218920f1c8612ac8ce8f7d233e482c425813306363a648fc81a912fe25dc3f28e690ace4822905d1f9110d467e2188f7d109605c48fc920d241625fc3f2864d0ace17348cf4e4395ca00045658abb0862390c90788ab0266435418d8a211d32190c0cc8f750e924762721d1f3109605c441e91d11c86464c8d391bb033244bc2828eb50732468a721c1710696390c735912ea41f2bc4573920f16051e163c28550a42b035425d521385fa25d2908c64b07da1702907cb0513be) (ReplayFast.packedGroup 6 0xd0a926c5bb0c69492e32985c6a493133c2698edca48f15b4125858ea48b044c0f1524383fa3b72920c02f03520d6a91fc15902351b6636c86a4a47b097455b51fb8caa47ea91dcd7d181209cc6cb523984663b4a91bcaaf07422a7291ac281056948ce09a8fbaa4630efc26884f298d308d463450f38ca243ca890d121053136866d08dbb055231428d7c0bd018e46ba917cedd03c1487e048921e9d9b04cc766420f841e0d6a6b6c1a9025a078a623cc471b3a312c1568d72988f35b415282b1188d35b661e82a91ad948b60998228860b02f40648304a45704b40d581e2a3bf18c48ef50578356415a914c4d52101489e1898de4a44b08140b45223846a0a7a910c3612081059e102811502cd42b61038edc9b2b301c8568d94a43f0e1c0174c6981ae0a625dbccb318fa31a45db521d820e053a659d21d178605e4659521d82e605d45e64e11890a384290dc2ef054148661c9844aa42f01941058117223205ba909c3450682082c0b4520fa102390e8dd8e42a41b2fac6dd82751b0d482e0af8ed31f5e48161798268a40712741fd425f9abe30246e78ceb04be365a8fec1a303be07fc08d51f5881609f28eac43f08d935c62248f9e96af13740d58b5723c614ca5abc52d0a5e11340d58e8c840308045ab8b429acb069c2974bd99cd204b418b45df8ed2177a5e8cbd917a235c46b251bf868a46f608b8634a377195487951b38b1e15ac2b6831b21a704b401747a7809e1e9a5f2c63721a52f665ec8be4a3472f1427d8bfaa30f0bd41345075a0ea46b28bec4a70aad2f6613b827117b145a60a0831c843f069c10f81dea2bb2fb46de82751b1104be722802f025e13ba8acc1e503c6087c76e513984a20b32769c6551da535fe056847297cb35fc6b88be4a26b014c7aa4fb182ca3ec288bc1130c6943fe06280d5045143a61109116a0eb080c0ef503f894e40fa82bc4dd0a5d411e175830aa07f0e84701501f84a2164a7fec4c50cb13d2e32885c29e53144c7a5850c9d972a74507814911393ad621591391ded35ee2ae907496b3175c6f24acf84fe2b3a59cc1ad0a652b3e21785e0948b29145b08149119d28be1c283fc945b15742ee49f9829233324f7c36f1fe927a632985c293cb13142618ace937318e482649b78bee43a232cd1f50f1911be3728fd288670dd40d2835a855719247944201898a132459e401f8bee0aaa000c2010002007c574413f8c6e196200fc433003e04fc86a91ba803f007c219846f040200040a0831706363a640cc89b71371278604981e493732b7c0108ad2936f3af41a5446f840211ba425c6510c6a1e862b88d7a8eb746040174711898a415c18d42018f421c443ad820102820c6c7d384f504822d641cc86411ff91d6e3d084330aba05047d3814106360904388875b21aa28bc72e47fb8c861c3a3fbc3bb09e51e863888af08e1f15748ae45c98f4215fa09fc5c92106133475e865510964644387823d027e13b41c591be8e2310cc388814106363a640cc87f700421d6c86a8ebd15ae09042ae904714291fde388814106363a640d682410eb643545718ebd1ffe19043218a2c8eb70504387874b82823dda388cb030aba050418d8e99035a06641208317000215fc3ae874515ce3b9c56d8ebd099a0d2c279865500aa3c82387cfa723751c0e381875c8dc7135c2b891708d1b0e9c8a3901e895f135c7f14433840210cc0008ae888670804219800113ad10ce346800104022b140008af5000210cc1b8864f2326464486a917d033206b40d2827f15be13143a58ab50dc60c4c11a829b04ae030c054822903c910ce50d86430e222b7c2628f750e921d6c74c819923b2148c2198af71436190c2628f750eb609043bf86570f261e6439c86e109ca138c08e8317069605c44be82fd0c2647f413e84af0e1d1d6e901831a8e2306b47fc8e9915a60c6c08e90e68d1b0804237c00115f10abe18d811d1fa10806346846f04020abc388835904fe0d6c0cc8ff90c9a2bb456e84c513d2412a388c3711ff22bb456e8a190aba190c8b5831b023a40fa346c2af158511be57882af84020abc59c43c58e8a4772157c2af08de0f147fc868d13a50f16157846f078a3fe43468ae4878b1a347fc83c515c51a361ad819906b213143718241046a0a6c1788f6f0a6e47743a4875b1eea186c2bf43c59ff246a41ad819906b2193415585f50bee3dbc29b85490e2243fc1e284c523ba1b8c3a4824123450f167fc8d791096208c5708a9f07e6444411e85710d1a46fc55880a9078a11d2237c46f06e20dcc1ba884b1ff226dc4f789b90fee13143218e4b0dc63dd43c982411d321d243af90731f7221347e981991ee2147c4f0839913ca27e4217853721fa1fea4dbc9b7098a1b8c12089948f431d8c3d049b7936e396e3218d679ffe2cfe120920088df11bc580846f06e23fe457284c50dc609047ff8643144111be1b8837306ea3fe4237837106e60dd44258ff915c6287c41b84c50c861b8c32b8f7504823a643c98749109a06643af8fb920e6147c7b88ab91fa60e645538537085e43f457d87fb87e645643b3c607094111be425865f055617d42fb846f098a3ad48b4905107321b8c1208e991ffe40ac0cc86430eba1fec5078a1d14221d141f990fd0a3e3dc429b842f09424562371c31b023a40a432e446f942e190c76f8ffe855f)) (q (ReplayFast.packedGroup 6 0xf9279fc4051e7d4bae80b82a0a5d315bc2f385c280db039c03652e78b6209a21f4c6c10e3a0fa2972ce8f02a1127e27d83e886130af41844401893e1002105c20b02dd4ade1c183e68e5f1834397432788fe0c9a81bc4190b623f7c1fd4fe587163f92106c20d02d11026210807e85c3126495b415b82b60d0a001c0ef05c209d420480028b4f169c81b52e38b9a1552970c0a103c94a4e9498bf50812380a949c405080e300a540c65f1501327618a8317182b01440a247519d9e1d4460a4c9384ee35f260ac55b0b3d304e95781bc982319542884a818cc2198c54047b79822324a36cc6d9193a116460a46d988b61154609408181020b742ed84870f6e1b6239ac0e308ae11ec39a80969e473c8c5bb478380360fea16dc08705b51cc602a83dc81bb03743c1443788aa4a4c2ed87310e4610da949c455252505560aa811a8e6b1cd425852df88ce44ea77ac1b306b535de77a8007001a0f925f6cd771b1209cc5f652af86be081c1ac4bb3989a4abc5d94c89910e25ec10a88d6990332245dc827519012fde204840517ed3d160e28f44a2e313348b852dd8266409a6cdc2811b352016331865f10094b6e2558556a5b3131409084e4984f0a04048808b011e023404a8c45184e10c40cd880498df13f463752d7879a49628ccc3c72331200e330866310054b56045808f05914b4e266928ea46b04ec7d3509f8116023c16542db85b61bd2375c091011e427a2efd2350502177c3755253a03a0f0c92c4c33839230ca7f9c08f1fe545fe325856f24a5219e1e688671f4943ae325917e9e030b2c16690eb1e014b4601584db176b14cc5da852ca59f4b3c1468358a59f00bc0da835aa59b023c0488f3898170a4460592cb859603d4058424b8ada092c7d252c98cbe4102963c315062e014495f4f6b86ca1ca2389c3a720f50d3e1a7851e8dcb1b942be446b8e261c32078c429085603c4074c46b1ed501be074806ea58b060c28840f181ee03c421552c387ee143a7a5cf4b225a0fcc2eb52c18ade17b295fc291052e095a8cec64723394af62b792bb8c0217b23b8c2f90ee1439e32090e6a573091481552b78726149422852b5a22e00ba3dac55d0f6a1d8c95a47b58c861ed295ac57f04820c526c9c5331b2614b291ac36124694ace7dc8f90a563198c937c3632081494e30085c0a377012c05a515384a242aa868c64b0c6940f61e684ec9ff746ec0174d858b6e4952107c44321a10826104820e9ad7192c30085c2996b135490c4be984ba49ba5ebccb517d22f5a65accb504ea09cc6ba4cb59ad609dc6c241f583e207a40fa8cb4977b07c40f48bbc97bf09c45ef430180da09dc1804fe78c8214e475140438086494a67acffb20f931f6264903c98ef454c1af4c25839a070c6124c73887e0e5a19dc23306763f9a001c48b000531c617882a087ff12441ff4c298c761ca2607cc0f0392070c61a4c0f9852073467a46d78dae303a637cc1718e2071463e4c6d98de071463b46d798da0714639469f8dae1a7a957c275188501b601a806ca55b2fac0bb8ccca557331c0bb8be6867309b413483391dad4aa680b8298a54f081c1ab87a88de7405c75543018de60c02654c1ed195101b613b806c98cf0e0c24183e69783045c0b74bb5841206da514cc6717822ed245ac8b51642052451452a581f207fc114423984720bb413352a3a18a011c0618ef681f703ec950c2e70615077e8d681ff03bd489608a9224892f03e4114438d892e0e34200529f891a12042a8528b80ba017c1974011865e4a2c02e8010a53b110c299529b82fe4a66087816aa52f0bd41365295841605b20cac15f03294a4e23d84b0a47300bc09483169ec30d2491c8f60a52318e4811861b0c3244c2947c13b09e14a360b38516a3c718cc2978533072a478a945c32b065e07dc0a752898932112a943c1411f754a1609991b4a50710f423a422d845a195a940c4490a59499e2de8428a4170d8c39447718aba1d8c3b892670afd473674291cc9f8f015490f4f618692482a4c5c4671f8d26262a18f608f8f198c10a83630f8d261e4c389890bee262a93fc06506b60454017527d852a0a240004f0383fa02340808f029edb07640fe81b7003a3db2792c0ef1e4914262848503202d1a9e02d86a6a4f73b5c13547e1811e022c16287e0a4f3023c17680d8a4ef120c1c183e48d6f0a7414c823d0bd5026604c86b70f1d319e0bc817718cd49d62b485eca4e715bc7c244cb820e132c27f527183363b9a937c30f065549b61cc84a3084938162038e04a4d71934034806509aa150c28b4bcf82ea05cc5e75029a052195a934c75f0ee63f4c933d1c9048209fc1634bdb85f209041388bdaa4cb0f1c82d52638b7a461a90ec1732439384629b8e1081c302b423a409b81c2026a800c02d2001414e31c90528deb017437a436d83da0db2003c05d000d48760f5921c80df102c01b806ea4c3011c764525f8c721ca2810c63920413a760298e9d028949762b883f89fdf3fbc32b43d780a60f5a366c4c50242139436681d28093012403e525b8bda397c2e551af811a022c8d752598116024423a5257811a0244299486990d2302292ac1631df11b260ab834482a7067427d86c90d76054a91fc02f024e06a426c923ea4a703c405952518ad60efc2c6522f818208849174bc182f205cc5e0524f8c5e) (ReplayFast.packedGroup 6 0xb2224dc49b230e426c26e9180a71f17348425037836a1e0e26e811a8b63106481b85b1005a1e0c06182689e7f3cfc7b3cf671c494e3606080d50979177622a85dca3433a948d08f9c9ef73b3c7bd91c69c17382c6d285db1c014dbe9b78e80a717017402f8cbea5e74bcc03d52b580c6011495a538989aa14424dfc365137d1cbe240872e8d5f041c3578efaa4ef0ed48ea4f05862e18d42758f3a8207040c25e4435886a3c1493b5147874e451c98c486b88e621ac2365387815a44a29c2c28f047d3e9681e86331f494e0e85e9381878617529bfc5d51e8d1b3610a86cca6fb18e4905537b830608928d3c639234d3e4e26286631f254de60bf851081f303e435453778b9a42aa9bac26920360b9c1625373874e2a3a9b8c63302c6046a903c0fd1ded195632a9206a6df480c77c51eba48e47aa903c5131f073e0c1799206a5a3342c3068d24810307140f480df0101102607e8408a0d7046c3d047518c7e1d425f9cc290eaa18ec1d084a717e6155c0e6906a98ff31fc5e78cb698fb13542a190a90c9a3d7c2884c5f91522bb224fce291c62317c603845701b904e629c84ab18f904ae0958139005d1226244849ea54b10fc9684bdf84ee2f7a101c20304513c962408f2496af00a45ab50e38c66438a21ac48308693cfe23e8f3ea4f3050c8f84ec585823b126b5c0471e5d262e2b78d6a83030604952448f891e262a930c06724f106fe10281be81d303dc0745001804e400286bd0d70bad477e03192608c2b198430a436d81d60db25abc01716ad438e26d91de803f197c00f409f813e438a3f5c0f30fd53b260288ec8a6db09ac134831f059e1bd21c3c04f070e11a41ec512186ae030406190ad2242044497052b38a523a12949c2f10bce3e02903c63106892e0e9498b831bf143be1e1846c9cfb2fac73e8ddea1973c5c2c148a99152085448d506d874e4aca28ec551240e1472789d0ef0cb9394617c84a30c25185e2ad93050c2e4c6233fc55b0aca19fa5f4c39920d91b563238be88d673d7c1a344ff8c7e4102265cf131ca1049677381c7219500fe26186410cae12fc3c987910f361ce43a087591fa23a7c27f84cb0aa200fc0f58173024a03b435986d4a6d7098c11f4eb7861e3ada9b4c63b1f250ede1db84eca20f193c8c98371220d19660cd86589fe33fc432b53678ace3e92624c63b18914d960909028a6c7156c8ce53618242439a6c8c25d1b212e0e5c18e16a2df133c8b78f20a6bf0d2491c8137062d4d7622185f10bde18cc337852ca6b7151c298852d040e18c433e46ef8a6214b43d486310c66422c33e8fd90be515162a28d6485770d9404a86ef05754d6630086aaa6af193c9094b098c7218ec58453558ade15cc15053538886364c26e814500a6012c838535184ba0524197534f852e08fa76bc343068a0bcc76b534d89a2134c73492ef09d60c6a9a5c74d0e8e1e8c3aa81cf0aa53d867b08314a69312bc01753478cc60c3c3c453458a8613547ce53438efe1d848ce52f98c8240a20bbc17717614a5e2b492fd25de41c411a804d05824be2834c5ab252d30461e1859487d73044834816307d54d06471836111f94cfe1b289d49f7b0d941b189c897e718ec7de46cb890e1b2a5f8cbf308ae2fc2776cc1b19a9360607180311b023bb25e9c031007600f45e9533d87220fe299dc019005205128a8c0c322a14ce609e812d0f41482e331920aa66f14542129335891e112a772c051009a078a02dc05b04ea0b4c7725333817a031c11353318502471a273c3a709cd44660899118a03f16347a3856b22511d6e7f1875a8d9f3e3c80f41d386c61b3c0e95149822206e26a9c04b229130e66a9845918714cbe02580b0a65b0e441fe532b89ba136c7345329844a34e250cca2114321dec5085327805a0a6414f82f118611a762bb92fc833f00f406f81c50d3a067a992c3571d514c8e014801704ad4c86023807c8b233e3c2c8531f85220b2a98ec4ab0c1d0e561ca844e9f6304f47d8531b827a0c6a98cc3a70af94c5e1e784f2a62b188472e51e78ace17348f34faf862a3ebc1278163005d3e8e1a48fa2a18f0474863531386920c520c9c051008e064a769c3491da54c461f98f9a9f63093c18d4c4d8c321eaa624c1211f2530fe2a58fb085630ac46268c3f054a31223a9c4ab0ea53e0e318834297f3461c2f64b8581a609a25c1d29308162fe20eacb83170a075263ec4311f0631f2978c06725e14ab69568d38a61f04b47da42b986ca025415c530d8bee183a1e0c3c109e94c2e0d4835f05820772984c29720c23d1a983cd97064a33aa982c4c3074e138a981c017025a476a980c2910be14bfe0a1916f06354bf622185f0a5f7093c0a1831aa5f302bc06180f71d4a0a6a3fbc02f1c8a1fda7fec0bf108e04047e384729e1711b423a8d9f81ee02ba6bac6610c763ff22efc5f70ac2177a6b7c0eb1e152c7628d8b1c85630ac46cf82ad1ae90ac615882a91add3d360768f4c8d970e0436552f781ea411a97ac08b0152490280cc46920314bce0618266a5e308cc7f24fdf8e2e39e2184c2e506113b5e76b82688f0701ec7ef87829e170b5c7854e7988fa101473c52ef8ad2164a805c1ef20150bae08182eaa5db0464926c5b70b7e18d28c0c5b5249945d633b85e50c693c368ba918087cb12041718f0a85d70bac7864007800e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4329806324c60fcc2dd4695810e020c0448c44893732a424d40e381c603b461d45bf9c8a13ca20bc2670d2a032406b82f5183a16fc211436d84660c5c0c8849519560d246438417008e099c04082f5059e035c77e82391e2a01dc73f8597080612ec8848f2f0592123c6e7836d1c7a37cc6af8e1d1c0e07dc0758cb786fe3292655c0471dee03f4643ce33092b0c5c77e80470466018c2d785a50b56125483c8ef7017a03040628ca90bce308e8fd8ffa8b6b312c69a8f65190d125618b8233008e16ac2d285af1dfa02040a3806304ce1a5406480d7183a125224dc5b51db9027602e81e909f638c46908e3b013a37320f4ce171a2e387c6e3809d810a1cba040c09d03d20274119808103eb42fc90281ed8c9e3b82040c0811cfe061c18b4081846602740c8849b010233446118f1504ce0b3c11c81f50b2e100c65b81ed199233bc0758cd919ba33141bf8087194907b60f68cd2994b01842458f0898470274119808119a2018c02382670192307406b80d303ea16fe2df85bb8b6e125665485e6810307d411981910936027402380631dfa3b8c18b90d5030e020420b83ed24720234045809108e211ec6118cb7194a32aa040d38f07ca3cbc046808f0116024437582a319de308c65b8ce3198a020465541f58322126c04e8077008e018c17a90c506920c5c0c3905b0b763b842de842305ea3cbc7a88423092a07d41bc80d883eb0a8c046808f011602446558cd91992308c66e8ce3198a19ec0fa806109060b446a14cd18ca63b8224dc49b217e193c66882330936481485f8ee10139334624d90bf013a306e0be907895c71324560449b9836126c11980470b9a02741a485af20f204ec08e90d51e5e16ac2d285b1032209040318cd501160b049af8c1d19524b0434d8397226e13045718cd11222246c48f8cc18c823ffa571ccc119a22b8c52c8ac90c72337e1b18f9299a32b4c57c92f9158933066608cd10bb6338266ac233013a306c0318cd519b7024434d935e99ab306c24d80470b9a02741a485af0686099479785ab0d560dc47f58cb9a1b20b2260dc5ab1dc616bc60d85370cf9306e03180470466126c13380c9183a035c06985a50b5e306c654c6351833137460c4c1d9e5a135c8864c1b8a9a33a260cc4db005d126e04e81e982fa32c418b409d813a4a8c65880471dee030c80880bd0466018c18b810f2692319204ec09d008e3bdc061901101fa02f40c8823300c607a424d84228d370e4c7f1449b87da4bb401741e9813a011c77b80c3202203f40c8849b00c6011c77b80bd0186404495181e90626027477e865301fa0314060819104661a6a3c7c63320d51a6e21183ed07e600bc3c185e78a9a19f204ed2a303d23bf40238ef70186404407e80db018a030405e8f1d1d2a0644201823300c616c42e685a50b563cbc18982a3013a194c31a82c90d261aac1c9802f0f0611dc90c409d8ca602742dac1190c6902762cb802f06fa3f8c26d83930372070423d809d184111ee60d8eed08f630720f4c1e92546011c77b80c32022194c05e8063068616d43d08111062d16d60238ef72546030c8088653018202f4777823300c618d418b81191c8a4ad40a284db2242464476e41e9808e3bdc061901101fa06440f485ab093716f421141e9883a4a8c0238ef7018640442cb80fd01b63c740c8840300c64e3c79782a3062e07a41be8fe320020e4c0e08c19013a306c776847b88b6337a04ec09d19ca0c0c34d871707ce336a0f4d2a3008e3bdc06190110ca603f406d80c5017a3c7474a8eef04664ad42d2856f19b2339c6648c23196e32ac6778cdd08f600f40f4848105ae43e223dc4531836113466a845b1839107695180471dee030c8088653017a08cc2db83ed256a0c5a0c8c41f0321104e0a381eb03ea07e467e43e58ca608cc2e0857126bd0db604380891b590c0e23e848108f638520c8c191244e0c5c6588cea832306446af8e7f1bc90b6e1f282688323489c2098403083a0c0c18f819120360db42da8ca30f1e1b0438e8e1d0b2e32a424485e71fc20b8471c41918806104c20e8303244e064483c8e94832332e4808840308261074181836d0ca6165c18f8211028e489c023823300c633cc6b583c303223bdc05e8fe5020a126c16d8efd062d0b6e07681eb194605cc3c78e8f05b506461a4819099e7100c209841d0606489c67942db995236ac6f78e1308f60b6a654c47d195133ce83c8f1d05910db6913836c9973100c209841d0606489c02383e5818641e477b430381da07ac02e823304723c541338ee3217e030c16782f50b2e373c70e8db51be638f423e80870c1a0f94181871705460aa4654901918c1107620e8e3299534adc7154ca5838a1f6a632c17d021e01e40b4436d9972104c63286530b8215bc20e80471e5e0a8c18f8cf320f20c5c74a8f1d1dfa32c416490d9069a357c6528ce719ba334c6648c2309020184041836c994b328c7b28c6098cb011c79782a3063e32a46528cf320f20c5c6b18f1d196231947b28cee99e741e47774cb9a10a104c82d4cb1830a0cdc9514ca9862637aa653c53721992f1e2758e82977b393c31a428584620b641424bbb977a2f1c0f58bba8aef15dc14785ec83e707cc0f881eb03ee33ca0f9cca703d207cc6584ca79952329a656ccff197207a46564cff83e207ac67f53918522) (ReplayFast.packedGroup 6 0xb6c0a9818b033a16c400382cf202243142d785a50b561734099808101da100c0b880770842021479782a3063e165c0c8800d013a387c7048c631ece0fa204ec2dd05ae027477d86c10e3a0fa46e383091b5103b621b8634813b342c1848d04810b38d416e82d71b5e0c246e5400d82a6001c1679011218a08cc0318cda800f03ec003400983f213ec9728488800f00240a982db0466011c0ce8007240a1734099812902763cbc2d585a50316165c771831f067a10840c3800d0a6e16c404081470a1e07e40b881910806018c31a8413086e03b43cf837d029a3a84229809d02a21ae436087230e3a12240428e0d06a237dc3658da6829b16ac2cb831f03f205c42018695029a07a404280e31949053670885cd1e5e0a8c2cb81f902e20174201835105c20bd408584fb029d03b6013853109bd002616d8233008e067400392050b9a3cbc2d585a51dc60cf4179800d0a6e16c4210815300ee018c76283090826068425089ee800f054c0408147000e406c6688238800f06740068537000e16bc2d5867c800f054c0ce85b1010200340fc842105b6062c0b88187080608cc5fe90bf04d2461c18f80d3001203b423f808509f6001c07781f4810b0214077836e810b11fc0fc805d010a34646858cf71a061834043832681db05c46f08db91bae12340fc84fb000e03ac6ab400d82a60204119800d217e48140a64009826603b2003cd770012001a0f6c1eb03ee34fa0a6c14703d903b61ac8fcc801b067416d81530316011c11980630b5e169409481330c6a00340468437195208e47718359037900360a6845303e617d402384030322020416d818702a605c40ce84210b62165c2d785a5046617340998ea1060612041c081eb083a03b4797800d063e08e478a835f0341003602e808508b21ab437a871d001a0f9c68a8457185511660418089185902160428f06883b0b6c119819d0b4a16bc2094381870230dc209c0910c6a0e4c95a438188ae115461a430388a60e046a28d590c6a0c0c61c438198b607ac06f8e030106114c22c8cb71c3238341b6c6350607149424c921883e70534229819d0842054c16d819103e616ac0998ea11c6a382422d8c6284cf37f422d8c5883e70b6c0a9818b046607ca0a6c19d08420b6c0a9818b04660534133830306a2461c6f043518b5638d2133c19d05b6054c0c58081028e011c119806320d2099c85f80c901a6035c2d785a5183a32a42a68de88607053407d819d0b620b6c0a9818b030e0204023823300c607a40f9d1871bcd07a618f8171028e100c11985970b5e16942d581330c6a336c21b8303195a37440778e2d0112017435686f50e3a042c6338d18834317ac65c414d833a16c416d81530316061c0408191008e018c0d085af0b4a05341b680fb028e100c119835104ce3b8c06480d301ae0d6460e8ca90a9a126c0f4841303e50d46099859702e20c7c31a8cdb086e0d441c083e998ce39e46ff438187d234546888381083910de0468e591952452220ec4811a16340c68a8d110c1a03bc21b43e98902017404281f102161cbc37a836f81da34ca1b6c233033a054c2d285f50102051c031823919a2336c2f585ba86a31c6438b86bd0e663bec7928d0a829b0b6c1198047033a06842e68153026604a479782a30b4a16bc2cb85f50b62108403b8171030e02040a381910806018c0a6808f061208e476292b5063e334466d85eb06fa401486c836f24c211e417a83e70e321af477d8d1e85eb12546fb42e19a2634246178d431a3505362cb85f504664b040a6808d1952304c0dc414d9c62347c0f8805d010a042c17a8da71bee352c31a82e11c1a121c36587250e121aec356814d01d60c7c78a8dc485eb122c7018daf0c6a0dfc17083e71c461c5439186ca829f0fa40a741f380ba1cbc6e641e9810e021468341a1846602040a38153033a42fc90282db0316493c0c38bfd0b6209a432a8f8301ae034c064831f203617d421081710322100c327867d256a15341cb85190a5207a40a381f31b72343402e808502163bec35c86bb0d8e068417a848b1ade355a17acda706a237b20f4d205028e07cc80d805d090207a4685808502164db40fac0ed1a6907a63978087010a34020cec1530102051c11981f5033a054c04081470466064466882650ca6011c16d81330252062c03b818700c60dc41bc8cdb036e07a40458ddd1a1e375469d8c5308ea071422c87da83d31e8401780d907da395a0cec04702a60b6c119812900c6099c06482f50f424844017415385b60c4c95180471dee030c808865301fa036c06280bd063e0b6c03c8f1d1d2a061c04081470322100c1198063083a16c42e685a506da3cbc1a18ca90c6a4ad41c9837d200207042d585a50b2e153423882c90bd643641a6835708262c740a9808918aa067471a81e91c2d31567048df903d30b5c65241539c1e38a40a98d1c833b017422a819d18ce387c16b81e8833b1c5438b86c70e6606747928d24963b371c6e18dcd1b92372c6858455163910760238ef701fa064420e84228b770dc486c449580ba371462a8e0d1a960b5c243841783d6350a1b6cef918450b6e119836d217e011c16d436d862e08cc0c8849506da128c77e8081028e011c0318417032212542dd836d0946108a622c6390c762d322ddc0470102051c18b8efd0466334477b80c50182)) (q (ReplayFast.packedGroup 6 0x1c5c6338331067618d432786751f3e17cc5d48e6d04de16646cb433b80261c9a198c8a916190cae17a9039099e192c276801300a604c46c741b382760bd417992ff002642a40d9854322823e243269039099e212c84a9077005e1ebc80b9190864f0d6c1af8679202d02e655582f306e2283c181836905ea189430c89710cae1e4437b832b04b20974552864b0c0215bc4c586352222175c26a80b88613180493943038cbe2a9a17ac661153d0bce3318a4885c3150c28842dd851a02b416e8389072611d216ec013248200bc1ab924485b7004c8678f99051a3062156d24303c90a0e3308e66845f0eec276409786ae06ea01dc03b055a08bc04b86e905050b5627d8f3e859f004c09e90d284cf03fc86f421b84c627a20fac10f02d107ce8de816883e32fc45d541ed8ac226da0f5c6190c4640a20f4c4c326d106862619346833b00e436941538a720d8c32c40d1861e096c1b5832a819f131462440cd9a6e07345d940bf8ba22f5a058c63f0bee3fc2034c6610e09019e1cc8fc880cb02b4166406382660c6a02cc141062d007695f8358802720f43f2801d019e02fc185801300ce018c6ca401d803a004c06880cd104a1534420881d0c82195c3cd8759219a20443c98739101601940318fcb102e06842619029218e12fa00ec8410026202c03480630c9a49ac4118825215e205c32e87930f361ce43ac87e924da1542009c8410a6e202c066806900ce007400988310c96016485285cd10521f940a98837016217d4888867d0c661034412881d198214e4120824510460c6c3f7852f059a0b1c80281ad2121054e03480670ade180488840b1802620c440580590b9a20a43f285370aba0674033806500c6190472e8ff104ee09c45ed84fb177d016600988310c9614dc034806700ca018c2e28f9b0b8e17d44148559081a207432091a31cba3fc413b87e4802720940a985f7106e17f424685f50c7e195c3cd87590f261ce4385853700d201940f481710a1e207429c853d1046004c85c86331f39004e32b879b0eb21e4c38586370f62033405f80590026204496d84ab1fde03ac17c86a30da2086c0e0920b01621bbc3ff9391085e463c3f741e98a6e1f04198881d0a72208c0d084cf1f123e7421788110ef64b6c1cc821509e605043e941a1903a033405f82290f820194031881719663f420a9c53702a60676198881c82a7165c0a9863f0cae1e6434587930e72209406780d10c1614dc98e85391022208c7ce84cf102e3a7c1cc8ea50946183a0a9c53700d201942878153103906462b1867e82a701a40328e1f09f633b20a8c27717b9053e09d8fba829b014c8f640fb8c7240ca07cc36106c623ba06dc0db180a381470d40ed8bd617c417892a881b72ebc5fb8bfa81733a1c7cf40b78bf21294307409d8bee177430740858ada08cc2c7405da0f600363ba8a2c800f011c119800700f64bcc99080c32022003432980bd00c60e449af400d8466011c00392f300f6030c808805d001a021204ccf47257d0216990867119a102067038e1d080a38ca035cae515de14e456c405d800e4c84035805d0316376202ec06b000e423462b80b700d602140408047000e01ec061901100c64c8405e823325e60f942d2865302e20c7c06d80f90106017463c8d51020e120437a81f103ee07e467b8d3d01da353a02ec0b700d6021402e8047000e423411992f3264239dc03d80c32022194c03180bd07ca169405c808102e20c7c06d81eb0132326c6478c850902116c01e868905460aa404e8c82813307ac041810701321bd42408266816f01ac023800700f603f470b406b808e001c11992f326420d24023800700f6030c8088063264202f411992f307ca423407e86530b4a02e405b8c4f008e001c03d80c32022018c99080bd04664bcc1f280f901b603f418f86530b4a020405c8085016e01ac0b8808301f631ec6ad810709161bd40f881f903da33e40768d5881f7020c003932102e208cc02392f3063e01ec07e80db01f6122c71a40fb83d61bd40838c8a80d701ac0c58e7c8173162c83c83131e0902de0238007264208cc979908d016e41e40c58c50816f08cc003804725e64c8407c807b01b6030c80885970102021404180b7017103b631a932523223aa205cc47d02e20c7c6a381eb0dea041c64a818b1ba502de73c80b70e2a15ec34c8f2f0546389205bc45b007a10141bf8e7908d60ec2042c00d008e001c11992f3264241e40c58ccc8103018c0238233000e01ec0619011264202f497983e50b4a021473b8081013b011c003807b264208cc97983491ad6030c8088653062e35e42098f9e810b02140039321008e08cc97990790316379a042c2d7010a018c023800700f6030c8089321017a08cc97983e505461694329831f1cee03e4846809d0b6a104c1b881a0813b0b5c1718dc0810b001c73b808505c60b5c04e833b1b8102760038e77198d02160038e77010a332c6588dbe810b0b54676833b1be9020604082dd05ae3672040cdd105a236da006c047000e08cc9798c1b2641001e023823300c6100c0c8808105b6054c0b880770316067421085b1000e0b3c80890c50b2e16bc2e685a50b560c7c7978133010a03b4006808b05860b04750879f08a61a6c05c80b7013a0fa46e382d11b51027638c87170d7a1ccc77d92d10961003603180470466) (ReplayFast.packedGroup 6 0x242c44e8225154208543bd47a18b9e357a3cfcaa30c721c8c20280b9209a2aaa3c7c4cd0d111dee2eb8d5e8ef3192c34a86348eeb175c69d477189e60c6c26984d1049e09240174405880a292222ac64b0c0219f21ecc54901b10ab67dd84ef09a605320f8c1f110b6115422d8bac829b0ab40f1404f9f7613bc27a84d309a20f640a6804f0559189605681e30352409c7d8831b049218923adce5121691d5e9558d34829b05341ec47379cc23ba433e47338c023982397c0ad22b11c9e305867c8e4b48940ef4723820605047c3824109ea0e6455185830ec61e6432e8aaa86a30d44524471d83e60d1a38cd33b06351c5e0dc914926460c6a2dfc391216d004e00985be8e2b004c654471180263062384c0130f1d1ba60098c228da3004c66d46cf80263072365c0131d9104ae009812a8d8f004c8f546c380264d32360c01326bd1af600993088b23004c2c846b980264caa356c0130d9d1a9e0098fae8d33004c88c469580261e82344c013109519fe009933887d7004c1f5467980261d6a32cc01325e919560098fe48ca7004c7e342eb80260baa312c0130fed187e00992ce8bff004c7c745fd802643d22eec013248116ee009923e8b6b004c87445b1802646ca2d7c013243d158e0098e428a53004c5ec45258026483a097c013025d147600990fc8963004c75644af80263e5a252c0131b1d128600990608937004c800449580263fa2246c0131fe9122e0098f268913004c3cf4487802639a2240c0131cd5036600980d8805f004c017447d80263912235c0131c9911662ad914688731dac8ce43c58ee61daa081c103153505ee2ba9208828f464c912834282072c2405c8aab209a2a8423e890b0872040c0a38a0f06e23e8c2eb8225113a08546af4147820611f44858aa315560f1421c864d0c86195c3c9879b0ebe1ce43618759028e05ec553846b205613042628241153e0c5418d854326f105ee21b84591555051e550889d042a04840bd92d91daa051c54f8537271111f621c83c515462aac55081031ff2193424080131ff22a7c262847d0c7e190c5528a0f095e0dc48c8829725ea448a23ec01308663fe454f84c50cae40a47ba87931f1a04743a487570ebe3ee4051831b0732090428e8fd30a6e11f4552448180023ec479d80e1212a4e1a23ec60126b24af47b7843d1fd111be19d8f8488732a7455584c31612040c21c8aa3078a02e432090db0e0a10dc22c846b8cae1e4c4f98aa688b30a447d0835926ba4abc727866d229218d418d855922d510e654e83c502062a8c55584c30c8210e400080ad0cae1e4c7c689f3161910e632084c30382195c8148793023a1d7c18d82411fa617242ac8aa1154a00fc300853921722a7a21bc90b06ca272a20ec24110a1104e74385ca881b44ec85b440586c6242a1f4c55b0c8a11ba1f3c3352529040e0818aaa87cb004c0568fd7216a038478181e2850709fc17c906282070a0c1f28a490206150c1f3835106c62a6c5508a9d1216130c32080ad1f1a195a081ca9b0506292455183e507ce0d441b18aa11216197405687931f1a1d7c7dc84c10c4e0e64296857f216a10ec120810305990f9654d83c595462a641c08aaa8633047418c43b1814648ba1c1c0ad01c2078c2179194839715bc92d41c78a72072c81d8ec70e6e071c1e241cb83964d2c8ee436b9e5e4d5a141ca9b153e2c241b5828314922a8c1c183b11626214412080b90f461cfc38843d1815a0b2a1c1c36b14920ec458483e486a71a2c3b8861085072a7c2628b0906d62a8c52480b90706193c1d887870f46199c3b1873f0e020f441f38b110ade4d6430085ed085e09fc14185370cfa0da41a9862920be1c421f3c0b90f550f9605c904c87a302e452483b10f461cfc3c387631fa6472c81d43b1898a0d8c1a88aab121602b48918aa08707131405c83b107061ca43c983d11c962aaa1e8c0b90cce1c045128a270c9615bc9ac86010bda10bc13f82830a6e19f41b490410c3e0d4a1c1c4c506c60d445558a0f1216190c05683831f1a2a821d8c4c50172156c507830f0c8e1e243c983838cae2aaa02ec43100b90dae54c8a9b153e0dac55184c50f9e2a9a1bfc0291e6d0dae1b585d706fd0e068af904a86ff45fc1b7c51526b10dae54c8a9b15462aac89f8aa486a30d844e5433d86c213fa198c36309fd0cae1d3903286070a5c1ac42f582b240da107cf9d041e18cc22192fd254e14c2179c65f0cc20e0c6338483201d02e605c83028367472c0f540b9817215a417a81b30c9618047cf832b0a4a18d20d9c2f30cde0bd405c856903663e7c85c82e285e702e42b482f505e642e419842f380260bd405c82f326fe4b342b4866906624bf41e8829719510cc617a80b905e645049bf92cd0ad206cc8eb826f00aa0c9e2ea858e85c717547df4037806e1a9a05cc2f50662150c0d982f50cbe0c9c2cb856f0c0242e45d483d509722e745d1848101722e6c17186ab0bfe3a1c3bc8fdf173d0cc6193832b8c96180405c867c864f173c5d3426f80263064940802e83670bd47dd801304de0bd426782f309da014c0d981ad21920c9c89541b385ea133c09d81b304de197c1128b8d0662110c8b985690c6a193c94c8ecb171509be19581b302760bd481c84cf05e6197c3308f89167214cc7ed8225036a2e7c5c68ba125fe0e0c24184390e4a))) (q (q (ReplayFast.packedGroup 6 0x342c58e85610bee3df47bd8611085e0a9c4c489bd13a6346e26293469a332b0c5658ac71536345e256930c9a2b241c8204be5939a0d845254bafa0da33d454c45b18bee4c721ecc54b07b10c8e26186430645166e816859a8a033ffc2ae916d04820e6448243238ac22f941f1859f064614022cdd1f30b6110d621a859a83ff1e4c5658cf915ed05b64fc816d253207fc5d74d138f262b1c5798cf915a90a0e4e88f6b122102c67bd8283016134466868d389a1f419c97d86ac97ef40b4928924717ed343686e8ae883db2bdc0f68ad29757159c5d5446f9fe611ba312c1410c49272e31789ca8b8319442e04c858c324c52257cc45095d320e8228c8298f7173489e4c498b9a321210dd04518f5081e2b9821a812f081c04b4bc787122f1a101c10104052d5e0158b56988b15ac6244acf8c6e31120e9c66303a527160518ffc80b7039c02d45638c66158a35ec08f0d79115e22b8d80937f07bc7a6430181ce0c021aec35d24fd1b0e96686c28d5b40b4356461f86ba187a0f6c64503d914a62948314920b0f4456780e091cb23941b189be91cb23fc1b088e491d723ac1b28361120923ae4e2836311d5342e4e783611499342667c8cf290ef21dc1b2888c91e323c41b289b49a0f4cfc48a4d0593a20d944884a0194020d8c4784d0390ee0d8c4494d01922a0d8c5294cffa132293a67ecac91fa22b5a67cc4c313e533de4ed836114b133ce4e78365121d33c64868365139933be4ed8365123533b65258363121933a652c83631235339e0558053225133961cb86310b8d2c36584844d01aa3f345864ce395021eaa44cc8990f5533861c58cdd80a60f72552c64b1549336e97d90e499ab19441f984cd1e510f5e31a838b09d60f5a552c6951549334e0ba8cea99a33c7c26a8688986713249a3479d9a46328c6af879d181112361ba837309192e1e32583f309aa30ca571cae3157d226633186190c46197c4828a7126ca2262532c6630cbe31545c38905012a29922a9c429240e108a16dd0a71f66084405385530a6e0b6a4e0c47d1d75239e473890106ca2702473c36106c6239a663ccc714a9332e8a686349993000462d49c795a63f44562490780022ce2476c9c7120e0d8447649c786c60d944e34cc786c6245a639c57107da0ed426d8c72998b192c38a4cb9990a395489e4cad8c9632b265bc4d1090d320e0a08f8709e713cc12a8c8288d700b41c7846a92b3190c4ac4cb384aa479a658cf5d0c6932b630485c29957197c0f44c338a864a347e74a358c82190c51a43c987e6491c2b390c319090ede1e4805109e904ae27783b7025506961ad8359034a49f406c4c2594fe14e453c4a33885610b41f683dc931f093c09b831a8fdf1fbc18b415d87e60574104850e92a7237c4a98095131d1b5e36b8c25186633c24b6c6630cbe25b24ebd041138718fc519490393ae245a474c90311d20d8c4e1490386ca0d844814ca9923232961b289d899370d845294c958a8a135482b9182991f00ac26b8f28991b0b3c18b4c8b94020d844da4c87862a0c5c9918c14990b19449884a338c82190c5194121812a04825dfcbbf058d320e126847c98f705049188f8709de134c2434c7986360c5409d834a98cf03dc8a54155835e05524ebc36513ad318e3258f548243048460b4c5b93ba0d8452d4c5989b2121a549c6630cbe2a4a62bc3651291148e187852298ab198c32f89c498a7125c627c04303c931261de858c82b70de40ad4c3985960b1c07a932e986f49d479c8c358c06112a5fdd01b17f520f632783712322406c41e4c2fa22e0512616c04d00a20792615c5b503c9308e46b895d033625e260ec6630cbe296260dc077031d30661e6858c982711f42764127824e1e0a602c1111d312ff60b18bac97f709a417382c697f3030c06b84ba97ef212c7da4bf1a0362fe2405d22510152fae4e9836512252f761e3919a97b7058c1a34bd9885a3da40c74bbfa2960b225d7cbeb191a05e469c4bad890e15ac2924bab8ad64dba19cc2e70671089e06280d5044d2e7675891169737130c8b24b8d800e10a259cc9d706c2295258ec9d906c2295a589d34106c60d944de4b11805a006c12b48118cc62042586cdf109322c222a2c4d50a892c262678d92954b11f431a4a9f899e18d2546c47d1fc129261f684df249928b695889bc8937006c24d4a27a44a0d6a512cf630205212e0a1884a93df134423e812b079e13d224ec5c50b86127492e45c18c66140c2e049e9859e07924e5c6330b6e145a4dbc3f10b8925c679787fe915304440de45d98cc6176242dc3910851212e098802e9083130c624483d90620d6a41bd19306e220c6912834690530dc43fe478383561e0a412c6090c0e0362411c7110cf120761c8924a902f43c434a48118cbe2a32405c10f18dd1ffe8df92128fef41e41a487ef89120c523f2c4d70d111f6e08881448fa711f411747c188823c2a3d8c2411f0d11be7d88fa1035211ba32dc1730cb517661b0925e88bf176422f42ad889217aa027c04f015a0ab2209c4130d55148e14085228f5f405c14f41d5812a075237fc53909923aca291c4310992066c37f85228f3f066c010477b86923ae23a1c43120251c8e0cd874282072a8c555879f0e46040c05c877b02763ae418d83490482283c8ab864320822a9472e843706121574553477b8e46) (ReplayFast.packedGroup 6 0x53c1e08aa9070d16560e785568a7b235c48e919f123112be146845f86be4abc8a4443b988a121c25740a78aaa1652049c2410eb5015e04986430176195c3c987390e8e015c22f8ac315a2347c55091e11566130c74f8fd1073204740538fd7070642d4070822115ba10ec25e445f8c86197c82080570c86024c32b879b0eb21e4437b87990d16070405d817108be14f440780ad224618ac261928b103e2a7456c80b70f61203e32b879b0eb21e6434581c10cbe02ec0b88001162e0d4405b84ad0c1e184c59f85570bf603ac17e87ed0fe2354229ec0bb02e2190c04986570f321a2c3cd875900ae117c3c987390e1614f408e880f153a2abc253917d074208444f08462901f195c3cd87590f321a2c3c98739038200fc29d880923c2204c4078abb0f63447c25686130bf6155c369c0eb1aa114f67e892371f29117e0e08abf1032205454d87b11595015e22f809300ae2b0c568853d0cbe04fa29ec6430cae1e4c39c8fd1023a3ed4053c00100eb326c4ea40578c86197c820845f00ae442432186570f361d643cc876f0cbe02ec099807500022c7459f919f162d01d688e8f8b1fad015e321865f2082117c32180930cae1e643b780bb0266015c7da800113a23ed40008be50cbe2cfc32b87930e72070474f803f075214dc29e85390636029c8138074814f29441b089d280eb195c3cd87590f261c2c0e080bb02e21ae4296842f162e4b6c7bc91f90da5015e02b80011a15015e128930f0d8e029c03a83cb00ad1b1e40d85ff0d8e2b2c4ba85cd233e2b1a22fc09308be241254ccaad1af62a6a482c6430cae1e4c3b9875f0c6e2b0c5688ae920da130c2ae907b20562acc9a383990482294c482800088bf190c049865f08be2a648204ad5815a448a54cc6570f262a6400089071a1633e44e8ca4f06c2274254cc6570f261dcc28080ad158a2b4c261912288bf197c3218a992082190c04986570f361d643cc868b0f261ce438581c1017605c431b8ad5158a20b45698907156a00fc74f84c305460ea429e853915be0b6c52a8af7268e4b6c255931d0da6117a56ac6430cae1e4c3af8aa99e2e40aa54cc133017520367c8919b073248cc3af874720f62032049c21b0176190c32b87930e8e04d47dd84f5073245b4406809315d120368c58bdd070f2ad45748ad3209e2b7a049c0bb070e024c1e68c828127190c32b879b0eb21e6434587930e1607040b888090126204c557880f15761ec605b84ad1db6183c30985570a7a1ec2049c13522fa47bc10881e50126118c1cc8c82901320244068aa9153247bc96d931d219a184c0f7929f0f6317ec77943878c86195c3cd8759026a040c3d88ad315ee12b476d85571fce14dc1088adf03ca3edc1c38f888f63190c3d88ffe8e1f190c4e78ac50e1e25d24ecc4871f4901761d3805c936b09441e38d0e921709449004877a33e2b5205dc0bb10ee287a44fc0511bf521de05d88770696317c9944877817621dc4ed8307069602ec4c087bf160121de05d834b10ee428457a487781762c0432186570f321a2c3c9875f06960164564915f1f722ae41cc80ad0eb60904576857f05ff189c89140bb85fe02ec1a58957136a288418387be85ff02ec1a5865d0f261d7c18a816d848209448158a1a817705b405d82ff0c86197c43b90408177227c0b680bb05fe0d2c18386430cae1e643b787930cbe18dc1128d45233e276448587bf1a95242e48588e3122a12b48fb49d99ab227642e68dbd1a760bf410a89d493b33dac4ec4d5991c6246417e85cd1b7934462b39170913f05b417f87770f87197c3d542ff914a02ea0b6cd1102da0d2c44382ff060e22343dfc2fd1b750bfe0b687c30f7e221c68881c10176190c32b879b0eb21e6434588a3113e184c30782fb05fe17e46a8c5571d4607bc778489f894612ac256889f223a2272688c16d1155323617e8dbc82db1d2c05d86430cae1e6434587930cbe0d2c4528001060e2c5c59f816d235e14a4240802b054e19441fa8f28970f173465c8b45849a48020b6c34b02da36ec17e89d0967f2524910895c962f332496448a586964282133c06504ce0f421e4c5cd079122862ea8de48f6b195c3c9875f20f60e6481582410aba1dcc6a7890513b902ee1a580bb044a34441a587b48e9f39243d546a3844a322469c465b862a0924646453f962e12ac5a2436794be12ac5354219a0da257a05dc6430cae1e6434587930ebe0d2c59f80bb114a22ac815907b0e1e09041cc888d22d21d6c450906d113d02ee1a58b590696190c32f80bb0f6a345205dc34b00b2190c59f81c10cae1e643b7865f0546396c57b8ae9158a467c5798219208202ec55a421995d202b47c684c509862b7c5c38ad28177209c41586430cae1e6c3ac87910dee1e64345931d219a4b6c2fa85fb0bf214dc0f782190d4602ec1b3874f0c960c3c33e83691d6e0cb432d853e9a9f2b2c8368aba967f195c3c9875f12fa2cfc8154d4b93aa085469c4d458cbe18dc46b8f6b1291350e18793509a7f3b8c11c83588b5f42d42d78d7e830334f412289cf20da27320b6c34b13f205b47ee929903023d5a69ec97520da25ca3adc75b00c934de6868d3a9a673ac48974d25983a33dc8204b9d973a0512690caad08622b0268fc65f20850a9e32f864300020a9c8204d1d939e2b2c563933114990a9e321863718b6)) (q (ReplayFast.packedGroup 6 0xc54897812902fe3a04344854315c22b948cf897881d72b142ae881b0cbe190c32b90411cba1e6485182410ede263c18d828302521b8c07542119226482c52840eb8d1200bc26a84ae8163242c32181331fae084475e82a301d6118405886570f361d643c987730a022ba42028af30aae43b4256810288c31ed457b40eb8cae1e6434587930ebe2b14565916d2056024e1cc8092816f195c3cd87590f321a2c25680b71fde183c2ab80eb05ae073c3ea87d11aa110165748adf098a2b52159c5cd1971067690b850e81a30974621404180ae197c32180bb008203440ce82b32082190c6788b1319e6195c3c987390e8e17e45898ff304aa3a640cc91d917d606d424385ff24110ace02b92350175067632f86432082190c06880010cbe02ec02b8ebd00822cfc32b87990ede1e4c3858d0b17ca33248cf8b1d170e0d4440783a10952275423182b31fdd034632f8643208202ec0ce80410c86195c3c9879b0eb21e6434587390e16094402b82a308c214f4343865f02e217e4680874f080a034496d83a10c491a1e2fd82511a32454c971898f18c514f62fd8311155911862fd86430cae1e4c3cc876f0e72094432f83c90a7a0a0c95885f912ba295c8cf874e833b01040c0c0630175042655687e91561018e128806281a320248f7819c8083015c32f8643017601040689041120e240a068c64301a24b246788fff07020904679813b063503463218ebd03023ffa020c6432592034402b86430176195c3c987990f361c2c39c876f0d161d640208ae9122e2ad4663898f12fa042456282db063634fc2308aa3074245f4312c1cf09d1118657b931d25b612ac866930d0bea073c650853715e63d2c651841522150b6e416811d02521394260868915e6467c57b4109956a04ec7dd8fad15be0e648c4843108c2074464f40418c86195c3c886f70f261dcc27b817122da3ffc7bf8241008231e418a831b1a7a05fc1218109175e41b41cf89f3098218ac2638f2d247a0042084c6430cae1e6c3ac87930ebe2b0c5568a990212143c6538d4e82130f841f98751158d034632f8643208202ec02b8ebd03820a8c32181710cae1e4c3cd870b0e721d646b38ae9158a2ad4312810915be03443f4410980ae190c32b87990d162bdc255930d21da2bca068c0bb0c86015c6b3897d156a3af456288271056195c3cd87590f221bdc3cc868b0f261d1c39c8133038205c41d4810914aa034457b931d25b612ac7f7929f0da5042641681c105460d3416d868715be1ad48ec8109207518965748aa3156a129c0ced17d22ee0e8423181ef033a13a221bc13b086d17ee09d8fb48bf33fcc18d811d026e04a427485ff22051656128902d131e0c6c09486ad0bfe0ef4017828d058e0b2c11f80f5254113ce2b38cc489971c2432583f10c0e172a21bcfa525ae0f34279440f88fa13ba027c13b07821894027436981861a4a194c92b125a0f8c49043238a7a197c1418c290eee315c8cf8ca485072b2c563919f12e909665899040845b0e3421241ff93ca2b8a0a5c65f0aba1b9202bc14b00ae197c32186370cae1e4c3cc87910e721d1c3b7874103fe09641168283208233cc5898d07086e3f447f98323023a32a418d91f10c96159c1268e990e2a06647738bea845b015c32186570f2607fc05d82590e7208b455f831184a2263c18d811d060304a427483990d5908b60ff80570c86052c32b8793017609647da82510cae1e6438f87930e72047409b81291fa21ab454d8ac315960e642568edb062a08b47f7840f12ea4a6c27d82771975096605d813b1f6a1d1c32f8637050641047da8b131a0e3fcc18d8e9903323b9c5f581b52462121a0ffc14b0c86195c3c9875f06220ca402b865f03fe096482041ff8c86015c0a583110eb6195c3c9875f06521e6c3ac87390176040c0ff92c90bae0c0457489c7095a1652180cde50546195c3cc879302e215742e48cf906a6090456185fb095a0c6c7f7818b06023022194ca9d15a641f455f43118c86052c02b81ed817604ec32f81ed20820c4448141ed8176197c820813b0bae040c19486570f361d643cc876f0f261d1c1888ae9105a245c0f68cc715ee04945798c79131e34fc76d8adf21c614dc7db914109610ca656983118aba3c5c2e442599a12240a0a5c14b00ae197c32180bb0c6e195c3c987990ede09641888ad9050609444bb937710ed0c4632186570f361d643cc876f0f26197c820873906221ddc6798d071fa235148cf8ca9221233c48fc92db039e238a188cfb5023a04dc0948fd10d8d09660a580bb02763eaa0a5c0570cbe190c05d86370cae0e1c3c98799029620845698abf15b20a0c7ff824106a60c6c4c785f7025227cc6898695098243420a5c643070e1d6c32b879b0eb21e4c3a3873903fe4b240a58ae9105a271c4818cc7024a04740e7898f15be0c6c265855725b6092429b84a3156a49dc8a0802e8297190c96486570f361d643c886f70f321a2c3b787930ee61d1c32f86370aba3dfc8b68fff19f20e6412080411586206c40a8cf32146049418d898f158204a44ba919f04862b1c32586950e2a18d4016828d0982187c95786a118ee1e241b4837304b20c44194814b0bf22ab428e846c8bf312ac98e92db073a3fbc2fc86851add1d4612e87508eb7195c3c98911122e33e448743878cae1e4c3a3875f0276) (q (ReplayFast.packedGroup 6 0x30840bb8c3a86070c0c000423f825a04f499e840501ae0a7411f470f962a2c1c2558b0e8da702e44478895116222bc1b0813e8d8f2f3c5e246b591d63ffc47342e191160b844ad46a59be64c1c12f45019c0e21a42808c088a37067c081440b8ba617620f7c23920d249d20cfce071812102c719410b97922f0c5ff8bb117ea301c0f78bbb179a146c085819e8d230324808447f8776407442541ef97ea2ec422d8c0281bf38e44298c611b9e38cc6cb8d5f03de11fc04182d300be037a344ce3f166a2d4c81f8b748d0f37ec04846859d0e16a47cf43e787ce289a341c88b110a21cc4448363252119461788298812317b42f78091067518a612e86d68c4f180493a415182a242cc5ea82751ae505466c181511ad118960298c2e8c27014c1ed45f990d2040a1d6cca31b6a357c6048c611b2e373c11881cd075a3fb22ecc3ff0205157e02882370c6a1b2c2b58256843b215442488010fea1f64613884e81bf037c10e453d91722324461884d11650ffe7038c0910d2102c1ff8e32870b0e147b1450f8056006c0a2450188163cd471944c78f261ce43ca84e908c1118e08e8cca88c3239438242d59b4233346f18c511bb2377c16a8dd2873f3fcc38a4387873e382c203838687f30fe45c1443581ae1532202c3911d1a4cf2006c00d20550eb60198031182d0c76029805506390e7e6008be30bb630321c3ce211c26176c6d5432da0fe4c8418e407f81fa01fa191ce3d1b9e1834719430190960c5a170c14913390b6e5ae88cb029228fa16bcb3d029228aa153c8c7029228ea13ec28113d509ee02a87ac84b71e14309424b967629cc9388b4084570c5418b8051045507b61f986510a260c5418b84d91829073e2db83448303198c1b1936882db12b43e34135a17e0c52077d343263903ae25c8dde813b3df404e85f70869004e7dd886725ae0f349189129009a004c12580af018a03dc2288ea68177245c0cd8ade812701941e882e525d5015e4c490a9087e06ac01740418082287c02080bb00ae03ac07780930f8503be32f8fb50266165450087aa81d71f0c02080bb012603ac32e8793142603bc3af8a1b02da27cc18d8315098a05fc1298a1681df19743c98a13143633e450a4093812623c2075c0bb00ae48d402780ea80af1f0c32e87930e7203bc02b8041017604d44788311142504d602b80410302024a077c7c300ae010405d80ef0bf623c2077c041017604d47da809280af010402b8a1114360e04509405780ae010405d813b01d63eec7d683991422286c50b907b08621d943968a1881d702ec8d8838703d9024e0008c8a80af02ec020805680df281450583811405015e5088a1b0702284c75e91b1101a45b41d18a0e808301bc07780570082024c677864301762bb407589db19de190c4c086570f321b843c98739208246a458082fd1fde12b45539109029e2bec564825d0bf206ce120827881df010402b89db15722bb44c091f9160103ae60e904080df010457a805713b6190c0378ac90cae1e4c2ec8a59000233bc077406f80822bd402b89db0c8602ec31b86570f26024c48d8f6b00de3072049c6430082015c0008d2480df04ec000831b19de090481140578082190c05d80930176010402b8af500de190c32b879301d62b24077d04103664082075c7930ebe02ec41d80ea80df246c5768839107620d43218171131e260432b87930f321e443cd875f0e721b8437b875901d62b247dc83ad073e0a9c08e81cf023e0c6c2ab84bf048211fc72e86290abe1a0c342869100de09f413d80ef04b61a9480481f906590a9e5648839107605c467e8fd109ca1304313862b098e15fc120824306360044094825d0d122bea141c17f04a7135432682e0812717ec0498ac881d704ec4c7831b0492432c23e80b787324a3a049c6570f261ce41884057808202ec02b8ebd15922c0441c88350382190c0b88aed0cae1e4c3cc879b0d161d640588ab9015a3e34313809300c62bd2049c75f1f72024c2bf40b189564c7496d90cd0c264a7c16b81ef1de5015e0208ad715da01045808839107620d40e08643017605c432b87990f361a2c3ac80b1157202b402b8ac9026a02dc43383cd0496094c00940b7809e02ea058d2db0956433498e81ef0c2614ec16b8ef280af130c7c640418cbe02c402080571626410a02bc041016e02c405d8057246a3fcc32180eb0cae1e4c3cc87390ede17e4191825504230934328856721e61f942fe40eb8cbe03aa020c65f0c86410405d8057008248d405880b70002190c32b87930f321a2c03a880f22120a9a05bc0b70176015c91a80b10c86197c07590410422240c26084c51ffe2fac12085430c9a0c549bc831a8423197c32b90410f2627cc48140eb99e6410205bc0b70162000405d8057246a197c32186570f261e643458d1519ea040c59f80eb21da0a9a075c75f0c8618dc2ae902b0ff63b7c68d89bc816f02c405d8057246a1c3a058c0bb00ae010491a80b1016e16547da86430cae1e4c39c80eb21464b22075c11d026e0c0205bc0bb00ae0104058923501d602c432181710cae1e4c3cc87390ede08444168af715d24b24663898f12fa467c16d8af306361b8c124802f02b20bd43678adf020602dc81d42118162190c32b87930ebe40ac1208637166e1e643b78793098213141418c7d04210a0e7f9898f0636) (ReplayFast.packedGroup 6 0x3fc2077c5f70ac203ba125c739126a1d1c39c92d904962d2249acb551682417449a4723934626744ad88e10e4625ba587c33b154d2c369188b1096132d2c1d38b2c960f0dd477a4b018722424c2b84aaf82062be431c8aae95f7419c66a438f8c020ab219fc56f0c020cfc888838f09bd2bd648f836314b9052e31c8a2315b62b9c58186490992052a579c4cf1f7640e4875884a95db246c4c54ae38cc24da2570cff306364c6c09682cf06060a5c338809095af3fcc1ac861f1dea0a2428e91d4854f0a9c5ad48bb8c762e2416bc2d71175207e409881e82b7193c0ad4861a12611d242ec86103d2217256ac6b10b252afe4a28b5f16d249c45b84ab9959e2c4c382873b15b63f445664ab3967a2d0c9388b4a91733c2c92c88b8819f2b3c589881315f2033c8f28704955f247c4568a5d15e205b458244fd811a022c05e80c70fbe088c27e4aa9a04e150c1374a99923e2af45788acd17e62aaa459ca9114f6299c547861714e921c65af8b4f260a2cc21f4c30f07d1218e5678a470f1a1e1c3b4876310c62a647e98f2290c72de45bd8b77238e22cc5bc485795f22bfc55e8adb0c2e2b321d0c3d5020612e41d045eb8be217ac3029002900f2c348498b088ff321c43ef88070ff2215c6138862954f024461a85f0954744ec64a43fb82060fec4344aa1820612e41fd8080953b1364699432b959e0caa090c12111592a6e6078c6d182d2a662c08ff70ab62df22f9c3570cee17ca291c83913be247c5118abd15b629745738523160504864ef891f157a048456641d5844a20e40ea4a839eaa1ab252cd02d0bfd1d0e5818abd15b60854578874315cd291e331865f15291fd65828af90fea2bfa317c62f0cd217aa0e9c91f14ba2b9c10a81d2877f0efc74e41d583aa277a514d0ad1d5219f2513c2991d56034c06b86050bcd0cae57c832b1599287e14c8eab1d5e034c06b85e6943319bc2f6445995f22bfc55e84591599075648f8abd042a075250bc5471ac9111622286030bd52856605804b263d124624884ba941f21242f885ed003630d20baca2918ea2f2c0ba8cae940731543d5457f8afe1e8a435c4bd10d50efe1df884a8007355c6a68d291a6a000c5e646b187161ac233ac675251217aa4f9c04b02891f4e0a187d31095215654088550f55279631b87a3208215fe39f861d0c7e15fa4f0c4290bf1200619d8801005d0ab6048808f06760ab401748c38262050c017838b1185206e40d884a8ca30cec01790930ca1274611289d11a6d231e81c88c693b7274459c880f0f5527464e8861b0c3218fc58e87c093a3195c81187930ebe26024c8d229228a262202bcf1f00ad0c6618c904a931b186c3e043198ebe0c644c0cb391fa62c724a9d107232606d464e457f89ca2b1a18cc6370ebe1ca431086630cbe20442bf8a7104820c640f549219a3a2b2248dce5f2579245e4838b130f55241e33189058cc22942481c6610cc618644078a6920da298247fca531496463c4de48f18cc626e2473c6610c46139453448c59672342c1c08be49183198427f41a5938a069245ec8c5117a008446048b7916e439c45e43bb9fe6050c1dd884a841f19cc10748e5899a08bc4258fa6907320e44ef48c9a2f620d48a448c786762a7a10ac8ad042a247a41ac0d305364aba3facb03003e277a3a8ca5724de246236cc65720821e4c48187f51951033e06789fa86572bfc1958abc88f715bc2f68e5f0b8507c636c81f102ea11ea363d0a3106a331a0a4c14911a100d65e98c3d006a2ec2344c7510d8e2ee21d0c6890742380a447c88f13bd230e0a18c129173424c01748b3951e0a044fb48af87223a346cc452f983e1c442974897829a02cc44ac0c11db9223e1b08a5c91132d4c0f48b6284fb2d4413e8a74872f18c43178396910b3b740a6922d03c121de96e91ae90cf15d4400d327100115c62b88ce485e72e841798b9e90ab241c6858cf70d1a2f92427cb4b16a612ac58d4849a5960b1a1d0c84907422d32426cb5116662e6c5b046518be219442f543a187420e94597484987460e9458d470f9c7e1c3a41dc90319e20e04679483986ca247a10ac21515e10526523814916c520d61c08cec8b9f173c6f947c18c7244c21ddc3bb0f8120b60158449176920860b38e4706b5207e8b39368903711245844789901a1e22409c6610cc62a12407c6610cc629fa406c6610cc62a0a404cb7f10a22dea400c4410be11fee2ba85f28feb1d7c7e947e587da0e2c5c685c68fab4cd428a84228573198415c4447888e1502067c945119a2d3c5b48365019d1f464e5871e8f8712ec51946cd928e2d4c5b68a9711a21b345ba47b789861f3a289c3910a250e161c2819e8f6b225c10a88fe8f633d0c39647ad899a04c411b855f25ae095a3c7d01d067503e607c8fbd12111ad635a9040839f30bc11581ce8f1323b482044a78baa12e42538c5d1b62389c71b85db12a50e161c283da8f0b04b409e85ff0c6907166518cd31811038e28a802b1e5100ee5e48bef18062ec45f08bd5179a038c0e2803a8eef42c41398cbc8ecb050c3c7475b88d20b242f491268ea331ac63f474fa25e482462c47419ec63cac0cf472d8ade1c7a066c0cd19011c7e87987e5005d1b6636c87b719211a7e2b79170895311b47e280da894f12a425384ad132112a64d384a91319091e34f824682ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d24274873f0eda238449e894511f6251c76089288edb0d8c33187a28e932d3c515884f1d7e266236aca9112de28345458a971d82299a310c6570f261e443cd87390dee1d64274834f0c42236447a892b125a350c43c46218cae1e6c3ac87930e7213a4958834f94be29cc53587b525b50abe09282590c420abc57c8acf103e0804322881311da24dc470893d1266251447d85390ab60c3c9a3876d19ae1be43a4834f0da923b6409836311da1be43b58901146e28e44848a3a92030d8c3228813061e2404482891119ae2d7a488c8130c8a0d8c1878901121339949384905861e26a45b88b5b04ba156c2cf832f09f63aca480ccd716d123b63228747157e156c9a38a37147249c451d481f90262b3c4848a8514f62a3c5458a750a72071c40f9053038635d2157c259024a188415788ed1386195c3c986631222235633189c30c6e26e467f8a0109864d1c2ad87508c4323fc47e44bf8c6e25844b3896512c6235433081c7027d00865368a8714fe29e448084c3184a12fc81481c300410abe12c862111fe04944e188ed0cae1e4c4898a5722ae0904482873913720abc67f491394d21984488d0a3137123fe128938325dd188609282590c4223f681682510ad24bbc85e8a0f0baa0a3c25090a1069604a418d48f38cc623e4836926f11e523e6331926f11e923de26291d0905b23e41b1882c8663198c4d5833111b923c649f893126a221f2416c4ff1479188636386208dff12842ea412584b204942679039105a1bfc0a7834a8dff0c541248300824b09642fd812515f22974511891f0c8a2bc4573863915fe2b6c2ad86fe824b049447f48db933e259c46d866106c626e2092c1251402270c32b879311e219844eb48f191ee4df450341259386195c3c98637024a198c18788fd11e2244448c84c923a123f648988f186c623c2092c9c3134a195c3cd87590f261d1c528866111fa293c09289b8934b270c31b86570f26294c56e8aeb15a2156c61949a192f2308c010897691ff09642fd88ed93862ba432b8adf15a61e4c3a38ee701762952475c34b1bc91e7e4d088dd12d2266c3cf89a48bf717ec452464591d628dc3228a4291d7191c3248b5e8f8f26a44c9896f11c212ac3e348e98b1e1e269c085928e07130c59044c791fe2672230c6371502195c3c987990f2a1ce43b9876f0d164104263846111da23a4475903b1fa2158404e41eb8cc6197c0f58a7085772b3c57c898514ba2b34331870284b30aec3c4825893a301044ef481b8ec22c0a3c4c11d10362c4c56d8a5d0f122b3247fc96f0f122662042c26b03de021240dc9c31626410433181eb14991e2633181e88c47195c82087930cc6188c39c84e512c10aee3c482bb04b20c1c40d85d111fe2c144ef8c8d130923fe09d83150482274240dd039026204ec40d804111fe4a944ec48ff823a46ec0ea481ba072206c12690bd25de0f1c2ea47898f122cc2450c44b1f3d1e2615d87890fa717446f2478984b21e247d292d7049a1f4a3c4c259057622841e3813b026204748dd8ab90ad24b3497785eb090e10bc849863d03aa2c4c47f87889573010429142bb84b20aec55c47238e46222a59fcd971afa48ec1388f491b9d1c8e39189a895734a6c1a58189031604ec59f811d16922ae43318a5c969317441838041122e110c9ae8d93047218cc85c86710d492cfe58985d110ae279e4e18ba720811dfe1d38b2081df26ec4fd89f501de279a3b0c2fd0bee18443be877f0ee61d84998919f14190aee12c8313069604ec58982bb00822454596cacd148e2cb215dd2ef217a17541e182bb25de42f42ea81ef07320c1c4e18b3b16262cfa381c70313bd2d064cc8993135e26b430b899c91ff195c82087930cc61c2c47f88fc967f195c82087930cc6188c39c84e312c11c0e5118aff15b6297418786470ab61c0c8604a61935a26744b789931332130c3319164937b3d7c29985310a8e2f0248ac041130909665308915162609647dd8af9159a288c57f8adb14ba130c18786470cc6335a12cc9c3167e26f412c866311f926f64e186570f261d7c9588a5514ae43044de4b3f93860964331895c92d7257c4b4896112d6185c4b149159eee298448a8041148e2c4c0a78acd166f2614596c63b145b1ca43b5804114462bfc582919f160524565308569122a110c94b85eb270524567bb8a61165a053c48a82bb930a247c5168241159a277c52e8abd160a18ec17e8663057528b61838b36922b28b446b890d921a247448a91f911c52cde85e81ef167528b64e18a61259a15a459b831b0482093412a87150cd249d413f86370cae1e4c5168a5b13ba198c7b54a2d8cae1e4c3768b13236e28b24eacaef236e275259dd2ef083e054259bc9c30ad2195c3c9870b063617ac2178b3592e6260c4bd918f12912cb62b48a610baa42f42f58fbb1f7d0f8e5118aff15b60f8c6c84a61965a245c1f4c81315ce2be44c289df14462bfc56d8a5d099218e41f4480f85fa2c121f4c24507d118864e1865720821e4c33086210cc6203c3af8a6926322982596cf7706362cb421b8b319662054a596cb310a462cc4596815390262b9c566891f15b6297457881ff0c76054a598c9c31626241c8204b2d8ad217ac3618b171e8e494484d8c69186d2c5e2c5928e962b0bf412e80951881029e8f480a68d0f4c8c343493585fa) (ReplayFast.packedGroup 6 0x2804291460d8c9a133463e927b120e148c6768cc71a02280425586431fde1d4417c91570482450c5ef45238c6e1c143ca8e4b1d9e2872155c11f004231f447e419192ae257446b866306c6410a091c64320821d446768cc7227e428a08fc11f00822c1408f8041130a2bfc40d89de823f0aac58282ab162600844c2852308a64d14578881313be0bf452e8aff1446247c41f884315ce0c3c323860d159a18ec2628cdf0e0a3f0c38d8123023e1cec25681910fd1183601082ab246a3d040e98aae8a470aac4c283071626297457f8af113be288c55e866304ba0bf42558fc30c722e3c0428af88557008463e891683a71334033c569225d00860108af500cd053e3bf8b3c80df21345bc40678042019c0e9806f029e148c52e8a47159e2c0c5668af914460aac56d45238ade180485c84bf94ba198c139cacd15f22af45cd8ada829f0084033814f00de454c30b8621148e0944053cacd15b6130c053406780422bd4037814f0042074c2b282731606019c8d342738bf62be210cc20116d62d0c3e78b2a83a700840a9802115ea0084037814f0aca17ec57c8639160621448d382410732427c3b8811d0276074a05dc63916062b9c2ae871b09922b6a010c04100de192c0a780210c0215bc2f682390826262c2e584190c56435c30690b90d8e02ec51a8d4f15ed02ee05d8c4d252241043318b9117462e041b38273043102ee05d8a0b1462198c09f40bb8c6e190c32b879520922a1c531870509562e8a010c04100de192c0a7856f0c0217b431582391316435c20985cb08224d6428a80bb083209fc30685230c8a008425f836311ad19164d089a68a4708e40a88ec508ed00860108523137102ee15f84768043286c32e86430f26008437d830f01760d52315d1530c2e0104310c60109f207bc7d446178b9a454a306c14f00de01042b2c64b0ade3d0c30093590bda15dc11c898b0826172c20883ed1f92212c1e08514882b2d344a18b5d1082232a155c55d061e0aaa15bc64112b1060693a8f9f0b9a08e4974414f829e01bc20a8565160a24545238b1313a22b3417e863b123e288c52e8adb1606199c187828109861bc43808355056e07240c04565829e01bc20a8b130c9615bc300891b15da172c27c85cd07da10442b090b914c22c1418389df05fa15943318b9514ea4dcc5334565959e277c17e8b130f0e2be47e18763109e41641d38abc8ac315bc32592bb144e0a4c954802909bd10561838b130c9601042b7860112362bb42e584f9082a1eac3318a5b0a472e5c5d1860d175113e634285d6878b157412287c0829f13e41e2814f0a4514ee2b38a9e8a470c1c1a58225160a277c29d8984878b0f1427c8561027626142b28af9160a185c08183c10a45185e52380f90c721e1c370876313be0bf4122905923ea3f0a2b2c561086e148a2b0c3070696089458289df0e4614ee17e82151a6110e64ef8b0305fa366a1d4c64b0c020ea42b7891b15da0c1c2e585d7082210647e492bb144e08d418d813b087113e61e28040894304fc4cd43c580de1804325856f1236172c57683a9060e175c20884191f924aec5138235063604ec1e2843986962f421e2c13b06961a8a1d4cf9f03964994743405d9326268c4d689b100ba26621cdd065078a467a0d0ca7b152a2a3c53a87b714cd01be03781a100822bd412c83218082291c57a8a2d0c762b32157d02d1f6a04dc09486ad270210ea12cc645148e26c44d7895b12de26744cc8561061e130c31d871a834301bc0d082af04b10bee4d689b3111618e43e342af8bf6261457c8af5148e085e31c8a2c8427097457f41a180de0102092c55d24d210e2037c1a10cc601bc3228259055e04942508213147e28ac51b8a4311f6130c2ad83630302472c3e042138cc62b3c187821326ba1b5457a827f03320d54380866684270c3c3318acf16820c84109821706c624cc4a286171251085e3c387050ec61cec438855b19ae4c6438142138cc62dbc436894316ee2d744378b7b165e0d8c26184ab204a438482a81e90e363f0c1cd83a90426085c29d811f0aca0bec7754321861e198c5678b4f169624bc59e884f169a156c12e836324161e9438d86f909f20cba0d0c259055e049403784a10ba22b3c548896f141a29ec5478a751166156c12e84c308864d7436a89bd15ea08e47ec8cbf17260c846c5406f84b2049415784a100de06844e186570f261ce437d88f90c424d7436a8a0104fe06641aa862b09c613941cc811d20e23b1418d46218cc6270c479882c834301bc18789c304b2049415784a1159e195c3c986fb0c4206849ae827f0daa06641aa88d5198d1b56221929d0a6218cc33790b88343195c3cd87590f221bdc3cc868b0f264ac40d086d5128106868af89230342249a36ac30f2516249446e89390fba23c40b880b08343156c0d046218cae1e4c562859da6fa243a037c9c304b2049415784a10b3a01bc50287491411167612c8125055e12842ce89c30cae1e4c39c875f0c421b543a4c6570f361d649ae8a55011e0a3c789839920e2468405587108dab174436389e68c432a2453b8a871fa2472c7e9459d9386195c3cc876f0ba229b44b08a6f04ba156c2ce826b8bea15dc1358d96894340b41288569010a23fc97790bd073217541e590a10836212418d828f023a4a6c2508715025218f431088bb0daa)) (q (ReplayFast.packedGroup 6 0x2b9c52e8a2315f2156c18786470c72038c56684c50c5a1b9466b874d07320e0c447411f8032016409980850022204c1578437111e2c1457f8a23130a277c566825d05fa18ec3c3831b0dc206ca042c0111026016400c808515fe2b9c52e8a23157a2be42ad8647061e18e40718acd098a047a071caf90c72288c52e830f15fe191c2ad8ae7108a204c0998ebd15b60fa4264877107321b92042c011003201640998fb5111e0c1c4098b0515fe2bc45118985157a277c12e84ab05fa1d847e18b03010a2e3a008c01900b204cc0208011204e0c6c071864b0ade1804091898b0b9617b411a827902da175c86b8a27082242d213cc56f22121d3c31040e380320164020801101c617448e7827902660c8405682b5063609048ab8e5d158e0bfc57543218cae1e4c3af8907063609044c09040856b2b145748adf098a448a13cc133204e462c027810306364c8c1d8814d0d5202a4762833b0be2119c23484a881c7006402c81330022409c02081c1055e15a421b831b048217ac3a7842f1386195c3c987990dda1d1c370890722f200fc07182fd126a09e42fa85ed04fe0ad458e825d191500fe5658aef15b201ac01f424380ea1ca4330866314f900460208011021b192c2b780eb8c02048c1b785ca802301640b88019038203ac19091cf120618dc32b87930f221bdc19e835506c60e045638a4d14262b0442f91570ab60974187839d0756090c9a3832f021a2064264801086c7284455b8ab1155a292c18788f686ab25cc1c08974867b1e6c3ac87990d16209c19e8af6864304cc0b881c11d7a41144e189070cae1e4c3af904106421dc41cc835515fa217c57b43558f361d643cc868b06aa217c419882f156e02c457543558f361d643cc868b104e0cf655a8ae9105602c2190cf17130103ae00c805902663ed40b881c1120e038c3d5807517ca316c32e91f90f321e6c3f887ed0d161d6405840e392fe257419e894880b3038c540801900820d2c02c864b0e9603ac14c91af06420d54371865a86ab223c1a9caf9160626141e289de86572dcc4fa83c513510c8602091af06962b345818af904020acc32d905107320b5684980e085330d2c85082b281d7006402c874b0c96038c020834b01d646bc1d0829905aa0c5432d9223060e2c1452e843913090b561f98c8e85332b345818abd15f208043e740eb80b2038c020834b160a0acc30b870f01d50166177801901c60104540834b00b24284566888f166d038e14c864d06960064071856f0c02048c0b685cb0dd60fd429440e386961f4c00c82990c9a0d2c2b492cd0902428429482d501c603b214cc0190e960d2c14c864b0ade1804091898b0dd6172c27c83ed0cb6158214cc34b05320acc188d0a105dd0ace4c28b0506960c1c3df89de8533006414c82b285ab23fc433852885670d2c5cc82b285330bbc00c834b026a15a496690a10a520c1c016802b00361114906816b1e3a01f477b8de50772030c06080fd08320a642a682d485670acc177c5d111d50ace1a592cd0a5200ac0b590a10f56322c4bb89f9110d03e607c88e1078a23ba10bc0770849066e66e87310635047e1d386e481f72d4459989fd004318ec25591c48033008407d8019023e05b40208b04823f0064582802101f6047c688856700321934020860102464d6493a898b0b960c8432e82ef06f61e4c060873906160cac80192a925de13041cc8e7509c605444cb411f803203ec0108b05008205b42b3864d0c02048c7cf811f0b95006607d8021042e2bd400c816d148e0acc52e8a23123e26145818af9061e18e41e286670f1a1e1c4ef87010e8a0d4c1888acd033631f4573419b83360d542ed8f70862348d47a0834b044a08543ba42b3804203ec00c816d042e2bd45818af9157a469c4288399074e0e8c1208acd15564b4c57d416d8ade18040918f4a8033085c57a80fb004200645238a5d123e261415991091a222aac566863b15e21c14256816d0e763f0c456831106590ace10b8019123e21145238af501f6008455e8af109560d8c54c8acd05660f242e68cb30c7600a412689df17d216421b1c0fb1a220082196c2fd13bd006607d8567042e00843268601024631ec93a8f9f0b96047c19082ef06f60304185832b0032261210bc0fb00421934020856f0c02048c2e58f4b189249d47cf811f042e0c84177837b01820c2c19580198532400c00c807b02a10cae128859308d244e2190c56f08aa140c89742178082180493a864d0ade048c2e58f9f023e4d1413f895712ba235c321830f06c6308c37e41238c0208e4960411f87ee15bc65a912e81f7048c57a811f004203ec1358af914ba2bfc51189850c72198c2ad8647061e1c6c10b9345065a2b9c2628acc855726bc4d889ad0bee18e41a9878684d70abc45240fb8246047c4c280fb0556064419040fb8246247c5118aff0c8e261412e8a5d0cc62bd4010864d15f2156c19580fb26fa1f0426683990ed609042cf928f20ce0f847944191936a17545fb4123824600847248191208613fc520419198fa2032091c041023e00840c88123268a23fc48385d10a4601043218e4b0ea241043cc825d198e1dbc1359362865b23fc2e8864d246a13347a0834b24f60cb480e8bed049205ec18041238322010408f80210556174430681230cc618645258a4d20da2952091c1230a47) (ReplayFast.packedGroup 6 0x195c3c987990dda1d1c3458061121a01e40318ae500d6147a03cc66519e6341c5f581c71a09018e4ea91b7263a2732030c8d718ae1ca4330897880431744008831b048200643188b170cda0d6c1ac819904fe018402088392356261458180ef004200f430a406184fe066431e862f085e01845828abd15e22b6c57385390ea5018632b87930dda1d1c02f806115ca01ac2904061921a45e41b291b680bf1e4c3858b3511ad015e5818a23073600f655e8b0308622b9a00dcdbb1bb234e46e98ddb1b0e314466682d300c2120c20b401980220d2c18b929908be04d418a801904a20a442e88041199e3624170821314450066008834b062a0c5c22f823500a237ec4648569003230bc3618634803300441a58315062e117c0288dfb046a232400c801b0d7a044401e401b80220d2c18a831700a2006c3ed803d8cda0d6a00dc01106960c5c22f831500a237ec2c582351192006420185690af602d409a8ff309c2212c1be8445044a0c1c351920d1a72374c6c38c511b76102403c803d0766017c04182d31bbe153438689bf1bc5006611a80511fe617541df80988023006405d81330022006c2a1905700c6262484784d50c9a087c900823700ae194c8ff80a9044211dc87684bc843f0044031801b268a00642a19057131210fc78f84d50c9a0adc243816c824f0c1c8ae89848177018c00880190036262421f93451e3e0d2c32d83150a520904177401b8032018c008821f0c96006c0999027017609647eb82e304cd02ee05d82b70482049c17742ffa64647fc0f281390d2a3cbc05183f1195a0362177c041111e0aee57c829990a22c0a09cd3230c9647fc0f286951e5e028c41285ca824f006400881270037087c00c8063002204e400d91af0696010432d829918e6175c47542b398e6192c50b823723be16b428e86550849087e00c80630022087c056922b10ee0acc0998ecd1fae099c124824f0b5e1c44017843f01c214b41da8e7a8567087c1a58310843f0064008813901760adc10f928700820aea10fc0190022049e099902700c62d14093843b188a06ac3c1918d0a51049e00c80630022161c78781271fba4632093c2550266409c35c81270e2a121c335843f0a5905b611b8f58827302ec02082b28177018c00c80110886219c9ae86d50c5e21dc0d580bb069604cc18d8235090e3b14076c65520e102ee43b935d01da0c546fd8ec5063a41c2031c0630022262420680110032018c2a19057027213543268133056e08dc5548c2d1e1e060c1294063803204e400880bb02da018c10f82af0c9604cc12c9027056e0b8e127869502e50ade9008018855f010442b421f8032004409c80bb043e09660999027005606ac32d918d024d087e00c81390176004409990272402048e124824f04dd018e00c813900c602ee05d816d02460104447816b948e09ca091c0bb008205b40088019027204cc8138b45060e05ac4c28123160a06ce25c870f065a372a0b5c041111e0964020888f1659048e65984f281770064008813902da05ac0d98aed0bae048c2b78133043e409c13c816f236a052c88884190c960c1c05d81510c6a0abc15acee523b50abe2959358817702ec4478a608367174418381330366373c90090bf1b2e379413a8c09031a313a0d9cb41017702ec157416b82da0064008827903662d140b5427983564c0a0b5c5690032004409c8133204e087c0b791b5029635c47cf82ad090e0b8c1e592ee8297181430180d88273004400c81390036052c0b5425b810a472429f41738492093c38a416b8032004409c801b16ae05ac12d834b0e9601045818af9157a2c14566855d199a2bc43e7915f0986451c2558755117e05cc2ab401b803200448d7834b0cb600b4015801b04df09bc33782ac84b7006448581398022006409c825b0a8615140a58455061a4af212dc2b30022006412d928704f102ee15b8663244202ea157c96112d20e044af4279869623145cc87aa84b70acc09c80410367192c300935903023a1c0e5416d80324a1c008414b8c9a26242a18aa282730acc00c834b002221dc02082ef01db15a4294844909b618bc076401f92aa26cc00f89ae821b26644f58b5106c20f1207dc361159e043419583c501f503be4ff80ef13f9047e3a7831a80432db45958b4300422d92086cb6f16f62cbc4fb84ab06c24712071c4ab05fa14e412d40bb92a2252c836894c810b2d1c2558b1880b30d544be404f952243044e44011803201640998011010a192c071810d017602b4027872f03c600ac08c81bf063618d42b793870732458c796820115f22b348288b02821b02140718011023e04345828ae7157a2be45788acd160612ac21883a708ba41bc389411f8176004400c8059010a038c0998ebd208a15943b8839914ba288c57c830f029503ae4d989931352268c4ce8139136102ee00880e31026223c05d835301c60214325856f0c02048c4c5816d0b96175c1f6856081770044447801900b2021407188131d7a2974511898515f22b6c18783a90c9202ea071c0850022204c00c80590266086c07191091f6a223c582898515e22b3455589df0c7612b48e240e38032021410d856700222c145738985157a2bc4566863b01d6185c55580e30e562c0a075cabd0956204c44791c513bd038e32580ea810b0044409801900b204cc042811f15fe))) (q (q (ReplayFast.packedGroup 6 0x18d420983c109bd006e008831b0032006c135805f013204941af8359255e06e4727802b0cda05b2092c041057a2b340958aff160a0494581412b959e46ac4d988e1134626744d481c7055504965118af90bee049205bc103145e0f8a04cc01b00220c6c12782491fe6103a02fc0110032006c13585d10636093c7f982911f420074957809903320dcc72785590aea02dc02f8985025609041cc81350dbe053c16482f915fe3904511414f814a11a40a585ee826b1d7c3a3858116de2d747738b6680bf02dc2e8824109de017c1cc812b80d6147421140b7871a02da035c10307fa176404080fd0d51017e4e186570f261ce43af858103fe138c562401b80220c6c00d80bb0ba22c446fd8055008e39bc2ec401b8036004418d824d00be01048bd8839033201aa04cd2af01322ef202fc0190ad2017c2c685d500220c5c1a5856923e20c6c0958635026a393c7ae8375255e19f49498f0a826b3fcc1af835b052a0dd428e81350056070c7cf843d071a085c2464135849a22bc243814f186104ae2b4831b1fe618c404c8295025604d401581550a3a070c7cf843d071a085c06c41c38802053e10b814a826b44142b4858d090e06e422081fd072e10640c7412b8ad2026414a83171fe60d6c09583750cee061428e822d1f3d04ae318831b1fe60d6c08d86771862121a04cc3590cee17b202fc0190022006c183831b1a7e0c5c1a5858b013226146cb8dcf101e017a01ecd971b9e0b4c01e409986363fcc1de8487020a0f0c517858b073215a412691f102e234fc4e186571b2e328c70e8dcf0f260b4c39c803d0cda0dd431a8e4f0982348c27183290392070c630915b1abd00f61a6835d1be633ac19281f70d7e3d6a00dc01106360c5c1a580191fe610dc05d82351bf627bc98b4019802200643258099007a037c25780ef19c2117c11c8ff3026a006c0958b01091104ae475801b807a04d402882410022006404c864b01be117c11c830900823fcc00d812909121a541c8812b0b95006e008803d08be026409a82bd05820c4c02880190612192c06f84af01de338411c82a3185e4a641ca85a3044a006a09ac01100320264325803d01be12bc0778ce108be0a2411c8ff3062a0d2c0c58129026e00bc34a83910b8e175c2128d531ea20b32077cff325f604c455240df84a2159c2fd911715a900f6008801901320c240208fb50636093c1248d3f062e0d2c3258ff301be03bc07583a115f204d474983ed07e200bc10985c30c6605542a68219007a38047178b090a72053a109c5b9023219c41ad4135808209042e2812b8bea0032077c31b049e09247f9847d09e20c6c124824f1fe611f47da864b0256336a06fc0110032026418480411f6a0c6c12083170696037c1008b0315f20864815855d0eba1d143b4803d22c21782006cb0315f200f400640eb9fe63cc40cd83890949037e7da85d70636093c1248ff308fa04aa04cc0190022026422f80db005b227c008845f0472192c7f9831518f20d2c09481370d2a18d4741802d07221ecc46440db8c9600442b380210c6a31e45e3850525de232204cc0190636004469f802126462c4405d82351bf601a44c580990bad01a6034917a8133192c2b78635076e137a010c0111a7e192c2b3824d0c6a0084300898b03021882010d17b106a393a00cc019013204ec010801108be0a4402084af131e3fcc094802f01a2017602b805c81a309443568a5907720c9a04cc01100423ed400c898f01320abc7da831b05223e8400e92af06e606e4338802b0bde112c062830b177d01764d8805d136617dc4d740b7880217ba04cc01100420c6c1248019131e3fcc23e8099016e010402b80ea81330c6c4c78fb505223e8400e910506e602643cb8feb031d02661648ea10fd6063a03ccabd09ce2b32034c8350e2d017e4fd825d1375008600c8011060e008422f91bb0472017c4c28063923e2af457f8b0514462c544ef405f88be08e413f8137025204ec08e83071fe6010414b802f00c6017c12089c30c6e195c3c987950dda01a45728abb123a0ae44ee406983fe18dc034902919e5017e7f98129026e0cec18a818b17ae17442ea83b90b250086010805f0082261402bc04115fe015c582402180420c6c8a790bf00f2026205dc35f255e1c5a03cc24113861b643308c8515bd018606d84270205017e008831b00c2008402f8985229e42fc04a405f8ad216341cc831b229e42fc12089c300f20dd433686710c6a49d47cf8e4f04fe10bc90c822700bd018601085690b1a006436183c724a218d433a863d0636453c85f831700c2026604a898480c30c1c31b86570f26018425c817101be365c6e7818d04ea302204ac91f157a2bfc51189df012a034203cc31b229e09041ac827f00c601e455d891d13ba0254630407983fe18dc32b87930f2a1bb439c806909c633ca034d1b700d2274a031c8d712f225fc62b88c08043004418d85d10b0e0934010863500c620d47278e9880c700442e8831b0b0e008431a914f217e090403183750ce2393c93a8f9f04fe10bc90c822700be261448f8aff0c52288a02fc9c30cae1e4c02f86ed0e8e45e44868365236e1b5c510825d15f9018e0088ff30ba20c6c8f8824d0b0e008431a847d098209041ad835903323d7413f867d0bea018c41c806b95e22b6c5738acd0a7235d2031c6371386) (ReplayFast.packedGroup 6 0x83c035824f00c501ae50a831a807f007400c80111fe600fc10784430daa0d649ac81b5052e01b4137831b00aa0134838403f8032004400e803f00d64c8c0318083130a20e418380471a7e016c1394083803a0c1c00c8011007e4c8c031804700d634fc02c883b00b61eaa031c0111fe64afc19d806280d74bfc8b786690d0d00fe00e80111fe60c6c18a834b026e04a419d801900c60c1c01f406386b217c4048867718ed00fe008831b062a062409b8129031605fc7f98239052e1c441c782ad0ba245d4352401d803200447f9801d04a2095401f8e99036a121c031843f077a3c2a031c01d04a200fc020801900223fcc4c2830704aa093427980b51a7e018a02fc66d06b101762cc8918807f004400e80191fe61ae42b4863504aa093401f405b972e2e0413a8b90807f09bc3359140803b004400c8ff3062a0c6c1a58129026e00742ca8849051a13cc068802e806327f44f68cab13d500760088ff306360c541a58137025217fc08e8c79060e00740208839006200840169377007e010e1968b04807f2e5c053403180223fcc18d8315069604a409b85ff003a010441c8307023a062c63c80b5160a00b4018823906b20dcc13681b30b9a0ac44ef4031860e0542016c9b10cbe00b200ed0bd25de07bc9a780430dfd006600c8011240200fc02f82491f6234fc2198ff3003a02b46b6816f0b5e016c93e851d0bae23ac94281331cf600c202dc35920c60dcc7a8403182e20c5c7eb818d015a078c1248fb11ada16bc2198ff324fa0af416e835707ca14742da84b10bae11e471c85cf1b2e31846e78c0903f6020c018805a803b00640089201007e017c00e8041048210cc02e811d0266050479e8313199a22d452282d70d1a0b6a02ec0190022480401f805f003a01041248fb11a7e10cc7f98317069601ac1d0805d0c9602c41af835903523f741b9802f0d2a0fb42e58607013102c693e8ec501624c2c0d485b50306132a058c64b005e1a541f685cb0c0e30aa02ec04100b901ae1248fb11fe6270200ec24900223ec47f98fa108de00740d48677005e0cec849930080bf00fc00880192402017c09e806a80bf004418b834b0032000401f92011a7e3fcc18380b100be01ac8ff80a900aa4a0c2da406b8002095c34386710605017e0088019007e48049918001162234fc02f84df0336036c2e8806b01ca038c008835906be2c449918ff304ae0cec11b87d50be503965888dfb01c7011c03440db8ade18044c585ad222101a62e88e6f00d5017e58893231fe6017c6fd8b0e80bf01548e1403f802200649008251168a34fc2198ff3060e00fc0008569008602c402f85d5183201a2058c373052a1c1a034c56923e63fcc2ea843b188a16346b685dd1f8219c47cf405f878614742368ed1087a036201fc011003248041288d3f007e010c000403f80223fcc00c91f3007e04b42ff8b45059e480418981410266094469f84330002111402f92751e7219a4849405f8a9a3cf4183927d01b2017c4c2920d199a03f445a814923820a9a02fc11d060e270c02f920d1bca3c740c3807d0842107c20c8dd31a7233346288de31bbe376427d845b0a9e2c7a02fc1ff205225d201fc011003248041288d3f0002010c01f835924ea30dc79c86772125010e2b4864b0c020604209403f80324804128803f130a2af458289df15b62b9c0718af0807f004418b89c30cae1e6c3ac87990d161e4c39c801903824804128834b02e23fcc5a291f300be00042b4806903fe00fc06d80430b1a0e6408484e3103220540588ac281b70c1c2ea858d1b9e0e6417e84e3139d010e93e8251000215a418b91f308663fcc2c580db06ae0394021818d03b90396072818f03ba2f0410580b322ea00ac06288a081cb15a411085b50296111499b8f9e81b710cc7f9835b0bba3f7422280998b6a306c06c40698cae1e6c3ac87990d161f8c4b9898312f61f9c058405f961a04ba016c99903d2267200dc129026e00ba00cc0110036117c11c80191fe6017c034864b005a0c24257828901b601441898ec501be04a424486950caa0e4484985710b9602642eb40df8082089410a8d3881b7017c0088069005a006c25780ef0612010422f864b047209fc7f983150696062c09481370d2a00bc31a86b1072211ac2e585d70bea10942518b0315f22c1487d91c8805b01a402f8011003600b422f406980be004400d85d100d2489c22f82910082174411c831518f20d2c0c58acd247604aa034c05f0ba2004400d845f04720064183806d008201a411a831518f21c640c58bd7130901b618385d1047200447f98297258e0d2c189817f0312062c0b88129026e4e2c0178c31088235f46af8dcf18121a946cb8e2b01ca01b433d82d30d1e402c71c405f8036017c32580df01b5017e00c80110036117c08e826b004208d446483bb00be080441c8ae715c62b3202fc019002209ac00d845f004208d446483bb048209fc08e89c303fe195c3c986ed0e72139467989cf159646dc4ba40219fe60c541a58129026e10ec2ff87888037006c00883170696006401083090082017a092c607136d017e18d824f049216541208ff3081e017a04cc671222a0d6c23a84730caa06bc28e405f959e0c248d5891f16062b6c5738acd15e22be40e388508043192c008831b1a7e008405d9323162208d4034856f0c02)) (q (ReplayFast.packedGroup 6 0x134020402d8032007401480111e1e4804099864d1fe608d40168fb1058216ec01584d70082144a016c01d002200640148f0f24fa480411a81330c9a3fcc01680010c66135c26c80b70bfa19547628047007a010673181e4807b063c11085b507b2446c9618062805b3c3c099864d1fe618d493e80010ad23b140f2822107b24b12014c019002200743268ff31eee04f44109201069600a4124865b0d32144a014c011003a00a49008f77069604b400c864d1fe6157c319848100024aec3e94029810600740088ff3003219347bb813d051a1a641678391025a3ca200ec0190c9a00447f9801d005213542a1802d06be06d4020803d050614341c887ee807b263c18d8249007901067f9834b02ce0c5418b851707221b2a016c01100321934014854309aa00747f9828d005a263c01e850d0722006a01ec64d1fe60bd42df802e805b18d41a5831710423a02014c0110032193400e803d255e0d7c727845f062e0d2c0dc802b002e00a41ac8373212e3ed488282a309ee3fcc1a6802d00822a7436785d7020648d41ed8af9159a0e946c68da519b2325c11882d91e361b9c35d921d1a920634113806a805b004401e845f062e0d2c1af801d255e00643268e4f0c6a0d641b991051fe60c240168511031e0f643cb80f3272100f600e80190c9a00447f9828d007a015c4c7801b0d320e442868209229219cc1ad4057802200f4410801d051a0a4400c834b00820c54128809101de07b45ac403d802200741488f77008246ac00e801102e20c6c15e824f1f6a0a3411c80191fe6015c371871f005e18cc08281591e5a046c2eb8357007901ae880838480af004400e8fb50522010418d82bd0582093c1208317051a08e400c864d1fe62a74017898509ae48242ac8057030a144a02bc5d119022ecc57c87c103a2247a00ec0190c9a00447f980a7003a0d7c03584d5036a015c141855f0629015e00880190c9a01ac26a8635003a0d7c0da805700820c6c120805f1fe647c42ff406b8022029c00e835906e64abc1af80190c9a3fcc22f80bb220a393c18d91f1023e08442c3858900d600b60dc802b220a1934016936f00ee0f62035cbab17b2144202bc011003a0d641b9835f014e00643268ff3069a05ec02b84d5036a4d1484b863501b60cec2b48137062e0c6c8ef914f0a86135432683070ba2144473183ac80af3fcc22f80b7017500862819110803b00643268011003a0d5c01084d50a8614d431a85e920290086008801d06e6029c00c864d00d608e4058867b00e6010474b829b063608f42848985031644b4036802100ad01ce00e80b10cf608e4053801900223fcc14b817b003602dc039856f1e9501ce008801902f60a5c7f9801d06e602c41ec80a70c9a0c6c05b932304ae195403980630ba210b42148f690a16063a031c5d500c502de2b4811e8163007400880a7060e0064326806b047202c40208e97063626140c58150816308e4053801900223fcc14b80b10ade18043968f4b026e47c2058c011003205ec14b801d014e19347f980b10c6613642fe813723e20c6c2e88655008e018c216842907de141c2468101031d018e081806310d102c60088ff30032029c326806b003a05ec1ab86350a2214342b4815902fe398c0c285d106760c6c02a8063012b100c3ce40639ea6146a00ec0190c9a004400e84d50a86469433e401d80220d6c00c864d04723fcc00e82090a923d748a481b90e2e18d418d8017042215a42c38589222601047858985229e025200ec01106b6441405383070032193403582390cfa0bc475791a5246a393c06080d503fa018c02091151f020a6c305831b02ba062c43591d7003a2612031c019002248243268ff3052e17f409b80630635029e00c864d00223fcc041835f06960c5418b805108be04443ed84cf0abd020e00c864d00220d2c035cff3062a0c5c02882350d3237ec31a855f0ad2301201fc19d0a1900b672791050a2100762aa8bd68033004400c801d24021ff40d68e9b1dca19cc297401d803200447f9802d00d609241278711003a1de401591410ce6187a00ec0110032007401f802d00d6029c05b80831a7e02c205bcff3049e09243888b07016e0dcc336851d24ee05b205bc61f076a2b5a058c5d10082040c4c280b71c0e2b341d28af8814f00440538317003a00fc03580831fe600b4127801904921c4415787790252037a053c06b0626007401f808300223fcc016824f0032092438880a70c961de407581b502364dec020831306be0b0448f8abd159a2be41d38a9a814f007401f804110ae020e016806b049200fc020801d0022020c18b8eb901de024611285d1042a34ea041c01900d60c4c7dd406b805a00fc020801d003200447f9831506360d2c09b8129130a020c1b980910cda01ac34a839f051a026616382cb014a0c2a048c01101060dcc00e803f00820c6c00c8315069626140948137005a0244035c26d00d502467f9864b0d2a0e7c1468848810700447f9831506960c6c09b8129003200b430f84db0ef20d6400e803f0082261411c806b8ba22cfa016c03f00820074016824100bf01ac57c402d803a017c01f804110720c6c08e802d15f2277c122806a80db0c1c05f405f803a004400c805f18f101ae41c829880c7011c0c7405fa5fe45bc6fd805e807f007400c8011007e0a447d08359036a) (q (ReplayFast.packedGroup 6 0x6f42688011044a18cc327831b090e03ae05e80c71dee07cc6378bb70f7101f602084c100fa3ed418d824101d608942e880b11abe186c686855b1232215c4539365158d03ae124824f0022193c26884d308fa22bc74680bd049e004432785d101d612ec75a8cda80fb2c4c03e80ef0082133c26981bd00fa089400183070ba20c6c8a78080826b39bc048c047012102066e78db518c231bc15488e280fb010431980110c9e01f454f8b1306361ae442292cd113101f60018041010201f4082cb1319c6054a040cf39072630da03ed279016a010426981bd1f56010493c84d309a2004411286330c9e4cb425c85d500fa31bc2c78f630fb2121a03fc5d30206020403f83fe81030f542e98081020503c65678a8101be2bd457c91331605037631987ff1f0609a204ac9170e8501763d587f880af3cc4358404180060c6c02e8041017e0a8c0088095020a193c31a856f1fc60894229805701e2047c2168403085212d425b924d0b66053c09a92df01b903c602b80030636017402080bf054613bc0088095020a3f8c1128453063e458c201879d01ba3d7c16180f1249a097a06ecc611abe328c604817901b9015e00880950082041432786350ade0c6c001805d017e093c2778225048215642d285a70b5a175c0a48425094612d425b814f24ae04d433c848f05920ba433e83470a6e202c48f865d0f361d6402b414f849e3f8c32786350ade114423a9259058619e40a780d902ab0de40b08346829f0ddc17b4149959e0e640a48af5148e3a2c57c41498cba1e4c3ca875f0b02331c4088704826b193c29685330ce61aca099cacf0ec61e6432e8af51d11017604a8041020a43ac18d824109de4c8c12b8015008e01540088fe30c9e18d408f805d085a10a492685b302560de433e812f841a0d1a02ec64f0c6a15bc2ac85a50b4e16b4212805d02560de42a3867c8257193c0b4851d02370ddc1a3405d96262a0448b805c81c708940a88c890176349c69682a51a6903362e8830700d735f46da8dcf1b2e0a9413880ba80b72edc0458c6f0f7101060088095020a0c6c27782411fc6193c31a856f0ab204ac12780e30082001c74a93211dee100c06080c501fa478c2268f5f0f520d1c33d805b06462a4c72480df1011016e2cb85ad05e6037c03540418022193c31a8559012a04142b7831b048213bc09580e3049e3f8c398811f002208947f187310482193c31a856f23c6046c92b8f5f03622edc341804100b610a4519924d17f21e2c63380cc80b7193c31a85a50b5a0d1c21282e900b6037c456412b812a00443278635020a15bc18d84ef1fc609042ac93230236038a08fc1030bae140208dd1e3176a06dc06a844c82130fe40814105812a004432786350ab20c6c12080b1844a17445d38d5f01621f0468640bf9e3a02fa079c07d081503be2e88ba70f56215a075c0110c9e174404880e58852018a071ca81159e037c57a913115f1037e36387aa817f3a5416440bb929a234c4a7888326c2255205cc0c1237102de5fc8f5081632bd42e48cc6814f08946448d2b1a5e3c6436d8284812f46048c340958022193c31a91d31f6a15b42b58225012a09a406b8d99062e0c6c19b85870b12001c5db8e6f10d21b4a04ac0110c9e18d47da8b130ad6474c18d85870b1209540488e6f265a21a405c803c81234c8400ccef7018a03f400c4083844a01de6448d5e80e713c42c4831a807b0c1c6048d971b9e1eac13a89848033366421140038022193c0478019062e3ed418d8235049e000c41e837123260f9c1a38007007a3d7408c908b0caa16ac2de89e0807b0dc43278347107a18d43bc9181249a16940d781b52116153474884931d6a2892014c5c91179000e00c801106360af4127823504823ed4762808f0c9e00a490d82a121b231c433e80c301a6035c8a883470a6e3bdc2a68f5f03e605a4388855900563ac4579880b0006025424e40038bae16b401e805b000601ae57a805d8f821052001c65d0f261e6c3af87590006109425180578b92154449c40038732106c2c08d0d0006358201ec8df11c2265446e40298032004418d824f046a09047da8ec5011e00a4319803d0c024d64112869b005e046408b8c6f00822edc003807d1316106488840419a062204948887c807f444486b851504f611da01ec01100320c6c11a828b04d2093c0148633057a3ed476282a30c9e0c7c2e882251abe365c6518c611b9e32247b2827519d630240f980c11ded00b64b586c70cc626e4198402980320a2c008831b057a093c11a8fb51d8a0c5c151808f0c9e18d49aa85e50bd215d419d826900524d6c11286ef0ba23d3c6af8d971946318471e8e1d039a0172014c64f00520cd49bd81610ba219f42a68ca318c2142c06284931c56202c01c8ef71ec60c8c39a8e3280530d1c04b811a803300443278019107a0dc48c99225068e35e400ec56f1962115200cc01924460c6a00cce5f0022193c00c8633063608d48018eab01a61c7200cce5f0c9e1bcc31a9017068e287c2f48f5f0a6500460088ff30032193400e802902663c3c900802d06be0d640d48373007a3ec412485bb09ae0e44289803f1cc64b841ec403d802200b41ac801d000200f431986710bd900f60088ff30032007401481331e1e000405b817b005a0d641b9835f035248043268635046e477c19d8655007a) (ReplayFast.packedGroup 6 0x43c1a386f3222e0c1c00985690ba201aa016c00300260514022803700da00b44c240378006004c0a28053008a0c1c99d850f00be0a7c071401380060044098801300de126c01b831304924d5c1808265206100de0098071000600440a1813100de427c33c84eb09362bcc34a8a8d04c64e1489480a526d60afc78e8315044a00f4327808103e639c410681e7224a11b49c68403044a05446448d551a8234a45e68d471a6a3574044848505be039c01b40818c9e0c7c1a3825f06f219c42eb849507e2172a038c011000601bc24d8013007a04c40388241062609249ab8301000e02f40638f4302d2088c9568d030f9621443e640718022000c037849b002600f4151814302620c5484f86790d2a2a3426784eb04c64dac4549385050e2a04227808105f20afc7a480b70616030406280b902d204242018225021601c46448d0d0eee18e468188a31156127c2a78fc280e3355467d8c3b1a8e349c0388d5c81030044001806f028604c4009909f0cf2133c34a8a8d04c600f40408f1d059902060a882fb0f3e268446d406f8006004c01e814302620044327808100de18d42768ed9045e11fc3c7816d047a02c63278315058e0b2c19c80f50616034c1bb90888103000c009803d02620044327806f010200443278003002600f403780af8286212404ac08f202e230a040c31326ae3b5c808805d81a607d2024cf1d1e920b1201ec14302620044327819114b209444da86ad26ce0f5a009c00302860044327805d002600f4024863301020c4c4b840818022193c0018013093600f45798081012a01242758633028604c49b588b881030044001805d002600f402486332576397c327849b0c0211ec0e585d70832050c3438af31152089418381511912308c67d404989da43ac76c847e807b004400180130936193c0248633099e020404a803d04c64dac18987fe807b00f44254095853a1cdc0698434810318cc30092bd1cbe289c88882930a2a1ada024c0130022000c0a181310c9e18d43bc856f0079004e02e8011044a0c1c00181430262193c2e8806f1e42004c2768ed900921e846e78c0919263222037c5d10286004432784d109d6006483f806280330064737405d8022089400181310c9e01bc02e849b23a6159c26784eb00be020418984870ffe031c0038169255a1f143dd87cd0f721f2461387bc8103000c098801100de01748e984eb04c101be81e8fa525ae32da02ec003028604c4008864f00ba231c403405d800604c4008864f00ba18d4268806f0626121c34887fe80df000c008864f00ba18d45e3859280bb2c4c0018143026215a42ff8a8100b9017e966848725dd01061588bd70fc100f681c8094802746ec589801314ca1eac3fa40138c9e18d4589833b118e200c3d588448007004400191910022004c0378225063609241278241000602fc18b8fb5008218cc327803d00be4aec04080af176e340c44c88ac815f18cc0f98117066e031c2e38391005d020600180410c6601bc0098fb5063602fc120824f049200f402f92bb0102340c44c8a471196233c099902a810300440098fb50bae000c020863300de0c5c18d80bf0482093c124803d00be4aec112864f176e07cc08b820d066a031c33e81730caa17d42d48a81084a04cc25180af0cba02043cd8759016240ac62f8557127502c66638898815f2bd415d40818cba1e4c3cc90350495017e11285d10162357c6518c091a1a05e42ad88a6807b0f0480e847c80270c6c12080110c9e000c020806f007a18cc95d801301022c4c44c805e81030c1c31984d109ea0f041e780490bae465c0418dcf18123cbc6494013808201bc18d8081007a000c020863300de4aec008831b04aa442499082251626193c54080130232045c5db88a3016a31bc0578d9f018a02e499e88532642162c5c180de816b220409f887a8027000c020863300de00f495d8a810026004418d8255049a442499082251626193c26f86b1037a101434d80b5015e367c0608b8303e62edc06fc7ab116102d601e80410c6601bc008831b22124c84112864f18de11c4251938d03e62edc43f8875110247dc439403d844a0c1c589806f008218cc00180b5007a17445d38d5f1b9e322468680df25fa317c20e831a81bf2c4c3d5832d0d9900f603780410c6623a401e8081a4a61ae201ec0410c6601bc4748255016a2c4c00180df150203ac015811901021a0405780c3018a40442288f0b0b1600f2040c8e9060e44a4112858b010103ae31988e904aa004432784df0d62424c78540df808202d403e863300de23a412a824d0022000c327927517e2194408b8671068d02d60088225060e01bc02080030c9e133c26984f5078206f41e680490ba64cb408180810f4e3d8a03ec023004e137a037c01100de0c6c1208fb50006010403e92bd0c66193c05a80f102e6201406f8844816b0044112806f008201f418d8249049e18cc32784cf09a62a940de808b01d501be05a8003008201f495e80110c9e0484112831b229e2c449918731029201bc6378f5f1d5206dc06080d506f212ec33e83470b56001c216406f96262264523841501f201ba0a4d321023d0486001804100fa4af42678094816b004411280410c66193c18d914f04aa02d435c808d01d502d6001807d257a02d418d914f1626338c09040b5808249e405a84cf09a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9201ec0110006002c8418573099a1a7c01d86e30c9e1ebc18d8143109602f478f83051dee01042eb8f41007901060458040807b245c3fc403b800600440058d110ace193c037831a8017000c008864f0076002c01e8241046640443c091870192034c7b7854303760144039805f0626143c353405f807600f480880c90466000c008800b04821e048c38f6f0a86193c06981bb00a201cc12786e90c660c5c9b883370a2600ba028cbad0a4a058c2599370807b002c01d803d0e322fea01ec03d1626002c01d901b00060c1c2e8831b023a4cec1349205230e030c7b791850a860ac44ef890713c900f6008800b0076000c327831b0a1e4cec0368269240a461c0618f6f230a150c74280b108e644a41e18e7a801700ec80d80030022420c11d82690192030c173803d001623945df400b8022000c841823b00163cbc0a18fa68017004400190830ad6212c005403d8022193c0019083047609a406488c3063500ee03880030022193c18f803b054600f40288313049209441a083450ba20ddc0b1822b2106017c90d8579228a009c1c8838b010641fc0818f631ea219c48ae8387014d020e26683eb0852108c07e83d880bf40c419d403d807601c400180110c9e022401e850f2676017c5ce85792452339c03880110c9e00f4044805f173a011499d850f0076018c5fc80b705420b1a02fc071007a4cec044803b0022427c001864f18fa22a404188e90136025416580ab014a17fc0b1805e81374cec89c82c70156486c5ed85fe81074cec0418c39012b486c172869281074cec89c82c7265e486c1b4403d802200ec18a80710006193c84184cd007a174404a80831e8208bc27682c720fe040c165936f014a03a473890471ec6480c7b740838022193c0388003099a02bc01dc071000600443278307007601441898341068a0ddc0b1822b210613343d68f210abe074c2c38589017a032c77b84bb0c1645740cf842d130e37aa01dc00318fa020c01d807081070224038809b010630440584083860e41fc5eb8082813702240018011016a01c4287811d0c9e175420180b111d20f0c31991cd01363c74204847081370c1c0a8809b130902d6044801100e2000c327908318fa133409881431f4a15b42b58395012a00bc74691bb017a03243058ef709da46642c2821d2476129a044c071011200ee01d831481632c4c08e91bb19c6075204dca81162618dc2bf84608113000c008864f03a601b2038c07100220c6c1278fb50006193c2e8808907220e2c2a98099a64217e2044cc7d063609241278077805a015601780550dd101c602e831b048201c40018c7d00e501c618d8011000601c41298f1f17f901ce4ed80ce80e3004418d800300e2245c4224071975a0154292405d9f4e000a02ac64f26e2058c0dd8379068d00b605e80c906164b52011c0551f59002e00184cd002201cc84140038022193c001800b1fe620f424d8371232648941a3826310960d0c1898071022200bc0298045023e004c8458f5d0c6a49342d28428802716ac933400b8006004432780130a1e002c01680510626051461781cf0456008c2b3924f22aa0de41bb80070b4a017403b8613023d01de28e842a80bb143c3988429023d00b6005801300060044327802d00ba099403b90d90132004432780030026002c016807100ee04741838b13113226145238031082a2224122832d1ae501de287856f26a643da02ec02d0022002c00180132676193c03b805d01120b1c16580ab014a0514185810f02350226008864f0006004c99d800b005a01dc02e830701c63c746238b131132277a03bc50f26a63a0c06d402d8022002c00180130c9e00b40388315066601dc03fc56f26b20db422a402d8022002c00180130c9e00b4038807780d622640b540718ace01be3128592805b004400580030026193c2b7898b0c4a4b8c016806b8d8e2bd2016c0130006004432784bf023a19743c9879b0e721d6423189c70b3a0d3a005c01300060044327800b00a20c4c0a2822b02263b5a005c00300264cec008864f005a002c18a8bfb007623fc474805d0c660b1c05882cb021e029402fc34706ee0c2a01dc2250ba22cfc03b400b805a004400180132676143c327805f1cbe09a48c392050186034c06b91510cfa07d47e68d990a9a0d0c9a98eff230a002c2e88b9d00a60392005c8e9001618cc299400b91d215ec1838453188e02ec01d8465006a01bc85881770eae01ac04d800b048d01be5898a03112101ae85881770eae026c13b869717922f845e68bef0d8a3d1201dcc4708ee00ec2c283c310ca0c8c4f1405f860e00b400180132676017c14f80e3019a3c7483f8c110786102423b405f805a004400180132676143c3279353144e3a0c31a8569019900b60018013267600b402f826926ea030c997405f802200b400180132676193c02f805d1871018e66e85d1085a018a02ed21b054201741a3405f80220c54001850f0c9e01ac16682cb05ca3d247a8830b018a366402f806d8ad21894977406b8006143c008864f1e3a354c997804b018a30bc6cc856900bf33742e8842d00fd00de16380f5059500b60018013267604745898307237600b472f918701de311c93a805e805b000c8dd8011060e2c4c009811d0c9e00b4089810f068e1bcc01b8c4700bf226401840378022193c001802d0226) (ReplayFast.packedGroup 6 0x2d3c7ea89ea801b004400183490076003476986e300361fdc18a9333000e065200dc003007600340088ed302be098c1a4801b006e064c12b401b802200ec001800d1da60d248e99313000e158c9998194801b00ec0088003006e003400d90790492093c094802d1045006e01b803b0022000c011826300362c4479780150d81006e01b80231cbe004401d82630c9e000c006801b1626474c12a84f30c4e1304402804520f1008e0258011000600ec01b830704820d248aa898b007a008c0be915d162625b44c286b5131a128201ec01100060d24327803b0096262c01b800d00362c4c8e984c10d722014788803c809700443278003007600dc006801b04820d240258023023a04dc7978dfb22aa4af40be830700aa48344c2405583d6015202dc8090efa18441968984809700443278003007600dc006801b16260d248e9824d04aa173426086b909ba0e3c05e8805266601ec0cb8045823a00f200dc53b22dd003601b803b0022000c327804520f20924128824f027604a4368800d0036099400393590542012c4f0902f25e1012e52484048037004483c8129049e09241a4864f0682262c1bb921b205e1a5440e801a801b000c008804520f204ec01b8251007609243688129023a0d240ad864f0bae0034132800726b242742d286350d62130403e804b0a3a109202ac7ab19fe331c6608ce880972a04567806b26d201543c6892f14ea1d14559400d800600440229079025204ec01b824f049200ec1a4864f068245541bb833f24360034817804a801b000c008804520f204ec3278349068204a401d9155067e05f41bb803704a2175c120815b0bea16842d385a90d6201f4212851d001a01560358ce2809704a434a801b07224442022c011000600dc01d864f00960154011813b025204dc0228f2e80ab00dc0258007002200ec1328e5f04c6000c327909d0b4a16ac31a84c10ef641e408e81371d062f1c79786d10ff617347858a81162612e49b48b8319c62c2a025c0370076000c008864f004604ec09b805300963a0a029d1d31e41012e01d801100060d243278341006e0e4458886711f5101162b3800b0b1900f642e93692082190442c403b8022000c1a48f610022000c327803b007a174401b87810466001c8088ee10192035c0ab86551b32278201ec03b0022000c1a4815b0c9e00dc3c0824d2022095477091870192035c0ab867d090e17fc2a684db0c6900ee001803b0ba200441a48de480770044327800306920d14011817d026e1b2401d8037049a22bc6f2824d0022193c2c385d50b161c5421280bd0196494c25d403b8006008c09b80110692193c3648037049a04ec8508005020900de00893130005008e0089079000500762ff8714801716243584005a59a1942001c00b002246447f9919306e2000c32780230222001400e876512a60514189804b006e0bb419b8d79007606e49148543139500ee060830b059900de011800b0022464c08880031fe600143b2814500a6012c02289530626193c1b88347220a081491484d50a86159c845806f234a16cc2d0842705d60b32002d19123260dc4327901b068e4414914854321160bc42f280050a82182a011c01100163fcc001919323220dc4327831b046a008c1a3901b05da1b8c00e829b049e17f46c2802e804746448c983710c9e441408a84d50a86422c8d2824f13123344002400b80760044001800b04c6008c01b824f0f62436401e83130c9e01546178145039e495202ac26304ca1b8c817884a806f008c0088003001600ec01e805b213e0c5419b805500e6098c13287d1006e0f6202ac011062a0ccc84f826304ca193c15093550c021cb422a807f210217041ec809f0bad008e01d800b0006004401192290b6e42da011c0110006002c01d803d00b6015400883070076397c01e800b04c6000c37190831096008c2d2808b05621fca02dc64f0ace3444617862504aa164a01ec011001600ec1318003007a0c5c18d8337049e016c3e8854300b9016e01d801106360c5c1128007066e023402d405d84c61f4437487090a9606ea01ec03d00ba00ec00580030022017c9148543190e0cdc4e5405f80ba00f4005803b00ab397c95e805e807b004401d800b0006474c7da84d509b22c4c72f81bd0c4e2a0418d8563018e02f4111808b18de1eac3ef403b8076002c008806d007a0c4c1159154807b00ec01e824f0016000c008805507e601c491485431e3e205a038c0030016004401e803b0492093c371807680ab0044001800b007a00ec124824f04a2014411282410dc6175c6af8c7d1946343462f8055132a13f2036c003001600ec01e82490dc60174016884a807b00ec001800b007a008c63e805100bd00f6001800b0076008c008864f04aa159c1088c2f011a022c05e80c7044631bc3eb40238022193c68884cd1e42050c011403b802201b418a831b007a1c6401d800b00060144037807100920b1c041800307e600443278f4b0c4a18247a8842481070fcc92a814500e7012c16540718c9e486c15083470186034c06b816313e63c02037c22520fe175c6af923b191101b6001801100da48a42a18e811ebe3f3a036c003001600ec028803d00bf2a045678b130f0e1d8c48b8af9130a277c95c8b028043008484040518ade18047a5403d8022002c00190830ae600f497d9067213e)) (q (ReplayFast.packedGroup 6 0x19cc7404019801a0044327800323e609441268025056a046431a85890b0e43540d18c530056045410d801909721d040e286d2807707d406e4025803e409c00e401b801a004400190d50c9e006c7f98371232610cc8c8883d052e06a40bd8655175a177416785d11d8a011c0f290ff0452009404f83fa804b43fc11480411541006e0088003001a006c86a864f007604b409e8313004a46bc02e8249015a196c32a886080bb193c7978687005b19c41a04025800600ec09e8141025a0044006801b0ba2193c670802500ae00b40914057801a00443278b111e42135402b4025804a00b400680250492000c01d813d028204b4008801b0ba20cec02540258022000c006801b007604f40968b111bf6095c0128b0e80770044001800d00364354327803b235e01549ae86d5046a3b140d580ec80ab435432780551fae02b40a681e3034604641148635108e03fc080875b1afd01568d7864f26460534051804d1e5e1a1c338814b068e08140ef403b8022000c00690d5007600b402a81230356077c3c14057801a004400190d50c9e04d407940558022000c006801b00760114124824f0ba243548d7804b0c6615642ba833b033647f48d6804f00aa06fc456868921fe08a40ec8101089607c455e4055837e174412081c10cba17240e2833c809f3c7424b81e480970034008800321aa193c374805701e60064048885a808b0034124824f00064114207403b80060044006801b0ba243543278b11264600ec813916f056a066c0d38c5300d248a4223833b154230b41148041820210b201dc0110006003400d8037a646007e15a814d009a225a00dd0d50c9e47cc128824d0ad200145f88635025a045c1a3811906f246b2006c0110c9e000c18d800d2326075c7f981db2322435441e801b00020a344f4838b072204f40968315059a03447a485d113c1006e7f9829702f627a2006c01f001a0044001864f0076006c133806501260f4405682e503c23d442958d7e8037000c01d801b0ba2007c006801106363e1c18a864f19c200dc8f181db059a3d2405b89e10722018a01bc0110c9e18d491484db006d00ee00d801f001a000c18d811d1f0e0114020855908b219743c987990e721dbc345803b1fa213a4272903b0c3a012c8368ade80971dcc5918b29164a2c9c839809c808b01941e882e506163d448878d7e80830044327801b003e000c18d811d1f0e116432e87930e72118c01dcacb159234847be8ac6803f000c006801b00220c6c09e812d1f0e193c84f85d1067618d400f826f2452136c147935d19c200da00fc00300220c6c096813d001a427c19d801b0ba200ec0bd86e9051e0f44553401b801a000c008831b027a04b47c3864f14b21ab4816838b005e23a400f801b160a2c0c56684630e7a1a2c55e8af10b622bfa011c84f16862c6c1e98b5080370044001800d0b360c6c09e812d14b240b432786ad071600bc00f8f870baa107c474863509820e6408e865d0e421e643458acb00360be4163901b02a225d200fc577051e0b2c97b82c6803742ec30880850bee2b1a006c01b00060c6c7c38307001a174400f80410046010c6e740238ab2146408e865d0f261e643af87390ee61dbc34581eb0f56332467b80751a162c7459c857d1a2e3f440114041803e006c00685d100220c1c001831b023a3e1c32786352452130426d80371b9e0e64020804380862612020c65d0e421e4c3b98920803f006c00680031f0e2b3c18d811d150201042ac8045111e2be43d187870f821cfc3b1801f009e0914086903b13e1007e00f89b0808b19743c987990ede1a2c3b987390ebe2a043d58243199233dc6858b1d16723f4481d8d170afa008e31f809c801b004400d8003063604f4096811d1f0e435432791af0f0a17fc260800d111e291c011400d8cba1e4c39c811d03d60032020c00300223e1c00d864f0c6a1304540831b023a00f44478023a6d22b3200dc00300220c6c09e812d1f0e4354327801b235e0cec31a92290e2a136c01185d1006e0f7434e90b90daa406c3388830806f004400190d5063604f4327801901e5003600687aa8047000c0088f8721aa006c18d812d027a46bc19d92290c9e18d42608307023a0c5497790bd11d20e641eb841b0822008c44784c716760cdc80d8a19006e198c5cf8b8b174a13ec53d403791124094196884f1b95008e85e92ef08360e643908d0b0f56198c5d1836714e5006e008830700060c6c09e90d5006e1744011800300223e1c01b8acf063604f4096811d0c9e0cec31a84c1008a223c4098af900360102022c0110c9e000c18d812d027a0cec7c3803d8cba1e4c39c811d08c6342c3d5866311cd00de0088307006e05ec001831b027a04b408e8f870c9e15a496692ef00ce23a458783d70982406c01e888f102642f459d8041a6d2266201ec011060e00dc0bd8003063604b42b488e9027a4b34587901b1f0e019c260864f25de0f5c85e92ef07320c1c08e8721167625d201bc00300220c6c09e812d1f0e435432780370ba200ec19d8023818e008a01dc011000643547c3831b027a04b418a864f0c6a1ac426f80f3072210a421180fd1dfd00de2b48ad48047023c05e80c90196421c77b8040801b118c68540038022193c0018349001a3fcc1b89193062a0c5c8839191068206d411981371046406a00dd3690f0e) (ReplayFast.packedGroup 6 0xe4400385d726b2109400d802901824852014c16907be4ab200dc53d115a265445b400f8022000c86a8037000a008c1278251001a193c18b800f00563cc40a4801b005200fc19980070cfa278451980b9092100fe0228125009e1f0c519810125c100a60088003001a0014011803721aa003c1288f310056052400d83170492193c01482650666169400392e70cfa18d4212848b1ca500a6002802304a200dc008800321aa003c798802b0292003400d803f008a092412782410c9e46b40cc8119244a20c431a83772436156402082291dee2edc01488ac808302849708e73059100fe128800d0022193c2b792bd1d8a00fc355401b862e093c12890d50c0e1824020801b01823bdc3e1401b84a23cc406c91ad25c2046473f801a8083169c2d58119008a46b2007c00300220c5c0028249049e094400690d50c9e1a543bc802f0caa0e4401d800f1452444419990750cf9003e303800e80770e443f28098801f175c02f814d01823c740074037800a008c124824f00060504207402380220014006800321aa193c18a8f87063604b409e867f0ef21ac41bf84df0d5a1a6c1c8802314524444132833326b21a4c33e80b906160b1a011c6070c121804638804913c2175c2128f51097603dc16240058006001413c80230063000c006801119a248a44c48543027a178c7b78e81066a0c5a011c0030022435400291af04f2003400e8023006204f4189836a8063004400190d50c9e001400f8023001a09e48d7801d048200c415a81a7007630b411480c3200600da01dc011000643540118005001a193c00f8279235e007412080311bf600de95e816b0f564a4440840238022193c0018005003e003413c90d5235e007401883070636047409e867f1046098c9b587331e1a081c2eb841902a2131c6268622803b193c8f991d30ace007435c826306364dac3998f0d040e1734342823e803f3e1c10d916e800b004400190d5235e001200cd1d30ace164c80690aa800b001400c801780220034001864f002e04b426c805306350066008800d000a1b8c0018019003e04f433f82cf0ef2098c260803700a23d2c2fa8e6126d60904011403784c61b8c3278487189244d42c94031918a223a012c5a70b720182011ca81159e011c3948ce300b50016008864f0006006486a800d004a0474096813d0cfe1de435884c106fe137c34d839100620c4c12b9357000a001c5408037271e12e45c18022806f2a042d5801310d212e4011c35126d21eac01140318022193c006869b0006006409686b1023a4d64540803d0b26223c4c28b05006203ec0d0402580220034001864f0636007c00b805302324c0a00fc003003e0c6a00dc5a70b7210a200cc1411f0e086c01b400d8022000c86a864f001a006c00c8ff306e2464c2199191107a06a480d8235175a0d0432a800106263ec401783910ba2013c4f04019801a004400190d50c9e006401d812d004a09248d782cf0caa0b52012c00d00760c4c001813d025a009400890d50c9e3cbc790834124260de426a8edd00823c7424b81e0808300940068003007604f41898f2f003605042e882410632049a01dc0030032006c006801121aa00ec12480ad1fae078c0fe8229018603fc15090628077004400180250ba2006c00690d50c9e2c441839323244605b401d804109aa017c06980d506f2152c39340418c9e137c6e78db5010e0b4402080d301aa0de42a387268083328c26f831f235a05a42938c9919d638e47158107090a07e40278c09038a039c37a403ba646193c8b7814d009a3cbc01d80d301aa012a01dd249235900960018019001a004486a9253004a04b401d40258032000c008800d04a20934327801b0482435402b802b00ba013c8d68119022a06ac31a85870b12407c0ec80250d12018c02083472022025c06b8f6f08a214dc23684a30c6e19743c9879b0eb215441214063801a004400190d50c9e04d41ff889c80bb034c808804480af000c0088317001a0064929824d23e6006c86a864f08762eb424385ff003a1754849863521de12d402b90110666461c06985e680af12d4327812b01a6012e1bc860b068e28a40ef404799ee2f9468587cf1671011632781548033004400190d5001a0064022864f008e0924189801b235e012c16784db13223b5c50b81f48097000c0228141001a011c12480190022193c6708313027a174486a91af059e012c1c886331dae06fc02b8c3f00c604b444281e10202061c030405798ca2782023c019000601140a080110c9e338409e811d0ba2006c006824100ae215402e4033994630246918ceb038a00cc3574045801a011c124824f002200642e8801b000643548d7806716ae3ac4022804a80cf000c00890d5235e00340238249049e00642e8864f005e19541c8909300ce262404889e080cf000c00890d5235e011c00682490c9e1954127802f072200642e8814d00c73c744f0405f9dba46b202ec88f10c5011e00680110c9e006400d8b1102da18cc991800321aa0ad400f9229034e45bc027819b00d1006600680110006435400c812d235e00ee189824d04a2193c5d6855f26ae2e1401d4025860e010c0ba88cd1122226c46885df119d00660018011001a0944126864f23e6435415a80250346046408a86350032017402380b280bb193c0f28229008f030c80883470083))) (q (q (ReplayFast.packedGroup 5 0x4ba005c0110006435418d800b1e3a3bbc0f2400b8022000c86a80050c9e002400f831b001a1c943c1801d1622002c18b80150666397c79792f1002619f495e8ee5015247fc959820308e10056008800321aa00143278009003e0c6c00687250f060074588800b08060c1c18f834706f20ddc8d6812b00360acc2938c99002a11b200dd00303820bfc0928f6d18c230246518db51b2e373c01c82750db900561cc8241060e165c0e0827b05e604e43b38f6d002a010c6e48dc718962f9c22b8dca802b19743c9875f0b062ce43d5400ba2c60522004c003000a0044006859721aa193c18f800b023a04b40a0813d0cfe1de435884c106fe3a0c400869b07224c9c54080150626095c9ab9109000e11b423a938d014605a40148e7b0012006c9b487ab04f9006e67b888d0502224a004cbe11b4636a46618db3080e002200ac011001a000c0058141025a04f43bc8e830d36193c33f86b1000a435418a80151e3a3bfc07e8470802b000c002800b025a04f40a0800d00221de41bf88010c9e19fc56a8acf15023a0c1c886b113c2175c21284a3007a223c0218fc31609002e008800321aa193c18d872500164c8c0a6805f009a0de4007cf2f068d002e001801121aa0014392831b001a0704327831f0436474c8849321001600ac08c8e5303c643fc799856108a211b42c580328017442410d90d500be121c005938d0d3611b2002c011000643548d7800f000a000c00a812d00620044327800f001a000c0028015027a04b43bc84db0cb6435433f88230492098c9c2802300363c74013cf490599008e0f99225041a03542268530803700440068003000a003c00a812d027a208c131864f02820064670877909b6047c20182490cfe4dac143827f270a130408e8519004e006c01180a1200e0202011c141006a008a013cb0300f22be2011c65d0f261d7c39c877300460be40a880588047118c56590bb010a14fc83d83af1ee5006e739815100b2261200cc61715050056008800d0006193c18d8173049e1a542b78b56801f004400190d5235e003c0068003003219fc0088005002a1b8c16782631e9617d432d8313270a4dac13f811d0c9e3b0c00d8af916062b342ae91471579006e32e87930f321ce43b9868b08c62b2c12d860e80330044001800d000a003c76180150dc6435418d824f049200bc38f84d902c6495479685ad2642040c25c8740802b47cc1288018801f0014006801100064354327800f002a009c05e80cb208a40b403e819b1dee12ec31a811f1466168c212400f800a0034008800321aa193c011824104a2092401b800f023a04b433f831319c20b3c9ab803b0d36) (ReplayFast.packedGroup 3 0x2f1a005c00500060024056801121aa193c18d8fb51fae078c12481fd0452030c4e280ff24560464831805525d500260018011001a193c00486e3002e002c09e867f059e1de4131800f175a0c4c0168f4a801f1304008800d04c6000c0028141023a0c1c86a864f0d421ccc0108f4b0e6e4424977907f073205444c2872112e9002e0048017001a00443718003000a4354327831706362eb400584d5245226242a1854519a243ac8ef86531d0247fc19a82290cfa0404012400b8c9e053402f804d06f205940074009800a0034008800321aa193c004800b025a04f433f88230ef2098c90983130d421ccc85c87371dd2)) (q (ReplayFast.packedGroup 2 0x422c249854c8003464c0d4882906e23fcc000830326b2115434d8499251219644f481a515c10016008800321aa46bc0018005001a00443278009015a002c096813d0ef2004c133806507a2003c0f082e50616334444a4013825a092416786550d360382007c0ad04ce01941e881e105ca3d4485a8d7f0a56) (q (ReplayFast.packedGroup 1 0x10cc4149191035200047d8828d0bba1a543bc8aa50e3e0b741c8838b106e006400480070c9e0dc486a814723260c6c0ed8026801327842eb85ab084a) (ReplayFast.packedGroup 0 0x22193c00190d5001a00147f983712326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30420 : (runProg 6 (evenMask 217) (s30420,get4 s30420 0) p30420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s30420 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z5418 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,(R Z6872 u52 52),Z1817,Z1817⟩,⟨(R u127 Z2862 127),(R Z7806 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z194,(R Z4749 u124 124),Z194,Z194⟩,⟨Z1032,Z5562,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7105 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318⟩,⟨⟨(R u71 Z369 71),Z4973,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2213 u44 44),(R Z7333 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3596⟩,⟨⟨Z577,(R (R (R Z5123 u32 32) u84 84) u96 96),Z577,Z577⟩,⟨(R u1 Z1666 1),(R (R Z6015 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),Z7581,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4436 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,(R (R (R Z5440 u32 32) u96 96) u120 120),Z795,Z795⟩,⟨Z1863,(R (R Z6913 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u57 Z2942 57),(R Z7832 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z287,(R (R Z4828 u32 32) u96 96),Z287,Z287⟩,⟨Z1075,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1075,Z1075⟩,⟨Z2024,(R (R Z7163 u44 44) u108 108),Z2024,Z2024⟩,Z3380⟩,⟨⟨Z453,Z4992,Z453,Z453⟩,⟨Z1353,(R Z5723 u124 124),Z1353,Z1353⟩,⟨(R Z2319 u46 46),(R (R Z7392 u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3658⟩,⟨⟨Z625,(R Z5166 u84 84),Z625,Z625⟩,⟨Z1723,(R (R Z6659 u44 44) u108 108),Z1723,Z1723⟩,⟨Z2640,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2640,Z2640⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z5500 u120 120),Z864,Z864⟩,⟨Z1903,Z6960,Z1903,Z1903⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z320 71),Z4877,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R (R Z5609 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2083,(R Z7228 u28 28),Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u90 Z485 90),(R Z5044 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1389 u89 89),(R Z5765 u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2438,(R (R Z7457 u44 44) u108 108),Z2438,Z2438⟩,Z3716⟩,⟨⟨Z652,Z5229,Z652,Z652⟩,⟨Z1749,Z6753,Z1749,Z1749⟩,⟨Z2660,(R (R Z7701 u44 44) u108 108),Z2660,Z2660⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4616 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5534,Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z7032 u44 44) u52 52) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z4919 u84 84) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5627 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z7279 u44 44) u108 108),Z2136,Z2136⟩,Z3512⟩,⟨⟨Z531,(R Z5105 u84 84),Z531,Z531⟩,⟨(R u62 Z1509 62),(R Z5812 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),(R (R Z7485 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5254,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,(R (R Z6825 u44 44) u108 108),Z1765,Z1765⟩,⟨(R Z2744 u54 54),(R Z7762 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4421 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z5424 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R (R Z6879 u44 44) u52 52) u108 108),Z1825,Z1825⟩,⟨(R u127 Z2869 127),(R (R Z7814 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5567 u112 112),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z7126 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R Z4977 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5666,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2232,Z7348,Z2232,Z2232⟩,Z3613⟩,⟨⟨Z584,(R Z5134 u84 84),Z584,Z584⟩,⟨(R u65 Z1694 65),(R (R Z6217 u44 44) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R (R Z7595 u28 28) u52 52),Z2596,Z2596⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4446 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5462 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1868 u108 108),Z6924,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2946 57),(R (R Z7837 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R (R Z4834 u32 32) u96 96),Z291,Z291⟩,⟨Z1079,(R (R (R Z5595 u32 32) u96 96) u120 120),Z1079,Z1079⟩,⟨Z2042,Z7179,Z2042,Z2042⟩,Z3386⟩,⟨⟨(R u90 Z469 90),(R Z5010 u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1362 u28 28),(R Z5729 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R (R Z7419 u44 44) u108 108),Z2336,Z2336⟩,Z3672⟩,⟨⟨Z631,(R (R (R Z5176 u84 84) u112 112) u124 124),Z631,Z631⟩,⟨Z1730,(R (R Z6699 u44 44) u108 108),Z1730,Z1730⟩,⟨Z2645,(R (R Z7669 u44 44) u108 108),Z2645,Z2645⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z895 90),(R (R Z5509 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1914,(R Z6980 u52 52),Z1914,Z1914⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z325 71),Z4890,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5613 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7246 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨Z503,(R (R (R Z5060 u32 32) u84 84) u96 96),Z503,Z503⟩,⟨(R u90 Z1423 90),(R (R Z5771 u112 112) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 Z2444 127),(R Z7466 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3737⟩,⟨⟨Z657,(R Z5233 u124 124),Z657,Z657⟩,⟨Z1753,(R (R Z6775 u44 44) u108 108),Z1753,Z1753⟩,⟨Z2664,(R (R Z7719 u44 44) u108 108),Z2664,Z2664⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z5543,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R (R Z7049 u44 44) u108 108),Z1957,Z1957⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z341 7),Z4932,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z7287 u44 44) u108 108),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3524⟩,⟨⟨Z541,(R Z5109 u84 84),Z541,Z541⟩,⟨Z1553,(R Z5830 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R (R Z7497 u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩,⟨⟨(R u7 Z707 7),(R Z5270 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z6837 u52 52),Z1790,Z1790⟩,⟨Z2764,(R Z7767 u28 28),Z2764,Z2764⟩,(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4426 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z5432 u32 32) u96 96),Z758,Z758⟩,⟨Z1847,Z6893,Z1847,Z1847⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7820,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R Z5579 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z7146,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R (R Z4982 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5700 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2238 u108 108),Z7370,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3635⟩,⟨⟨(R Z595 u108 108),(R (R Z5145 u84 84) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1701 65),(R (R Z6435 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),(R Z7616 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4450 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z5475,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R (R Z6928 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z7843 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4847 u124 124),Z295,Z295⟩,⟨Z1088,(R (R Z5600 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2053,Z7193,Z2053,Z2053⟩,Z3413⟩,⟨⟨(R u90 Z476 90),Z5023,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1366 u28 28),(R Z5745 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7434 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3690⟩,⟨⟨Z638,(R (R Z5188 u84 84) u124 124),Z638,Z638⟩,⟨Z1735,(R (R Z6727 u44 44) u108 108),Z1735,Z1735⟩,⟨Z2649,(R Z7680 u52 52),Z2649,Z2649⟩,(R (R Z3923 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4486 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),(R (R Z5513 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1923,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1923,Z1923⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4901 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z7256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469⟩,⟨⟨Z518,(R Z5067 u84 84),Z518,Z518⟩,⟨Z1461,(R Z5784 u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7473,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z669,(R (R Z5238 u32 32) u96 96),Z669,Z669⟩,⟨Z1757,(R Z6796 u28 28),Z1757,Z1757⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z7729 u44 44) u108 108),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4716 u124 124),Z164,Z164⟩,⟨Z971,Z5547,Z971,Z971⟩,⟨(R Z1973 u118 118),(R (R Z7064 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4953 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7294,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3534⟩,⟨⟨Z546,(R (R (R Z5115 u32 32) u84 84) u96 96),Z546,Z546⟩,⟨(R u127 Z1592 127),(R (R Z5845 u112 112) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2547 121),(R Z7512 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),(R Z5290 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,Z6857,Z1797,Z1797⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7787 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4431 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R (R (R Z5436 u32 32) u96 96) u112 112),Z776,Z776⟩,⟨Z1854,(R Z6907 u28 28),Z1854,Z1854⟩,⟨(R u57 Z2938 57),Z7824,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z269,Z4822,Z269,Z269⟩,⟨Z1070,(R (R Z5587 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R (R Z7154 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u65 Z431 65),(R (R Z4986 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5713,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2295,Z7382,Z2295,Z2295⟩,Z3647⟩,⟨⟨Z599,(R (R Z5155 u84 84) u124 124),Z599,Z599⟩,⟨Z1712,(R (R (R Z6555 u28 28) u44 44) u108 108),Z1712,Z1712⟩,⟨Z2632,(R Z7632 u52 52),Z2632,Z2632⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4455 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5486 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6941,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4864,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u54 54),(R (R Z5604 u32 32) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7201,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z481,(R Z5036 u112 112),Z481,Z481⟩,⟨Z1376,Z5757,Z1376,Z1376⟩,⟨Z2402,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2402,Z2402⟩,Z3708⟩,⟨⟨Z647,Z5218,Z647,Z647⟩,⟨Z1741,(R Z6746 u52 52),Z1741,Z1741⟩,⟨Z2656,(R Z7692 u28 28),Z2656,Z2656⟩,Z3976⟩⟩,⟨⟨⟨Z88,Z4556,Z88,Z88⟩,⟨Z917,(R (R Z5517 u32 32) u96 96),Z917,Z917⟩,⟨Z1931,Z7021,Z1931,Z1931⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4911 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z7270 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3498⟩,⟨⟨Z523,(R Z5093 u84 84),Z523,Z523⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5798 u112 112),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2507,Z7480,Z2507,Z2507⟩,Z3762⟩,⟨⟨Z680,(R (R Z5242 u32 32) u96 96),Z680,Z680⟩,⟨Z1761,(R Z6808 u28 28),Z1761,Z1761⟩,⟨Z2731,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2731,Z2731⟩,Z4076⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),Z5553,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,Z7075,Z1977,Z1977⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z365 71),Z4960,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1182,Z1182⟩,⟨Z2202,Z7302,Z2202,Z2202⟩,Z3574⟩,⟨⟨Z557,(R (R (R Z5119 u32 32) u84 84) u96 96),Z557,Z557⟩,⟨(R u127 Z1598 127),(R Z5858 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2556,(R (R Z7548 u44 44) u108 108),Z2556,Z2556⟩,Z3821⟩,⟨⟨(R u7 Z723 7),Z5303,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,(R (R Z6865 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2828,(R (R Z7799 u44 44) u108 108),Z2828,Z2828⟩,(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4392,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z5420,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R (R Z6874 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u127 Z2865 127),(R (R Z7808 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5563 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7111,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319⟩,⟨⟨(R u71 Z370 71),Z4974,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1206 u32 32),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2226,Z7336,Z2226,Z2226⟩,Z3598⟩,⟨⟨Z578,(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),Z578,Z578⟩,⟨(R u1 Z1672 1),Z6041,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7584 u44 44) u108 108),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4438 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z805 u96 96),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1865 u108 108),(R Z6915 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2943 57),(R (R Z7833 u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z288,(R (R (R Z4831 u32 32) u96 96) u112 112),Z288,Z288⟩,⟨Z1076,(R (R Z5592 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2030,(R (R (R Z7168 u44 44) u52 52) u108 108),Z2030,Z2030⟩,Z3382⟩,⟨⟨Z458,Z5003,Z458,Z458⟩,⟨Z1355,Z5726,Z1355,Z1355⟩,⟨(R Z2320 u46 46),(R (R (R Z7393 u44 44) u52 52) u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3663⟩,⟨⟨Z626,(R (R Z5170 u84 84) u124 124),Z626,Z626⟩,⟨Z1724,(R (R Z6675 u44 44) u108 108),Z1724,Z1724⟩,⟨Z2642,(R (R Z7663 u44 44) u108 108),Z2642,Z2642⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z868,(R Z5501 u124 124),Z868,Z868⟩,⟨Z1905,(R Z6969 u52 52),Z1905,Z1905⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),Z4879,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3437⟩,⟨⟨(R u90 Z486 90),(R Z5045 u124 124),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1390 u89 89),(R Z5766 u124 124),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u127 Z2439 127),Z7462,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3719⟩,⟨⟨Z653,Z5230,Z653,Z653⟩,⟨Z1750,(R (R Z6760 u44 44) u108 108),Z1750,Z1750⟩,⟨Z2661,(R (R Z7708 u44 44) u108 108),Z2661,Z2661⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5536,Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7033 u44 44) u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z338 7),(R (R Z4924 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R Z5628 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7281 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3515⟩,⟨⟨Z535,(R Z5106 u84 84),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5814 u120 120) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2521 57),(R Z7488 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3780⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5255 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1773,(R Z6827 u52 52),Z1773,Z1773⟩,⟨Z2757,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2757,Z2757⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4422 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z5425,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R Z6880 u44 44) u108 108),Z1831,Z1831⟩,⟨(R Z2874 u120 120),(R Z7817 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4766 u84 84) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R (R Z5570 u112 112) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z7132 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R (R Z4979 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5670 u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2233,(R (R Z7349 u44 44) u108 108),Z2233,Z2233⟩,Z3620⟩,⟨⟨Z586,(R (R Z5135 u84 84) u120 120),Z586,Z586⟩,⟨(R u65 Z1695 65),(R (R Z6219 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,(R Z7603 u52 52),Z2602,Z2602⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4447 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5471 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1869 u108 108),Z6925,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R (R (R Z4835 u32 32) u96 96) u120 120),Z292,Z292⟩,⟨Z1081,(R (R (R Z5596 u32 32) u96 96) u124 124),Z1081,Z1081⟩,⟨Z2044,(R Z7186 u52 52),Z2044,Z2044⟩,Z3388⟩,⟨⟨Z470,Z5012,Z470,Z470⟩,⟨(R Z1363 u28 28),(R Z5730 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z7421 u52 52),Z2339,Z2339⟩,Z3675⟩,⟨⟨Z632,(R Z5178 u84 84),Z632,Z632⟩,⟨Z1731,Z6723,Z1731,Z1731⟩,⟨Z2646,(R Z7671 u52 52),Z2646,Z2646⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4478,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R (R Z5510 u32 32) u96 96),Z897,Z897⟩,⟨Z1919,(R (R Z6988 u44 44) u108 108),Z1919,Z1919⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z326 71),(R Z4892 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5614 u32 32) u96 96) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z7247,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3446⟩,⟨⟨Z512,(R Z5062 u84 84),Z512,Z512⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5772 u112 112) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u127 Z2446 127),Z7469,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3738⟩,⟨⟨Z658,(R (R Z5235 u32 32) u96 96),Z658,Z658⟩,⟨Z1754,Z6782,Z1754,Z1754⟩,⟨Z2665,(R (R Z7723 u44 44) u108 108),Z2665,Z2665⟩,Z4028⟩⟩,⟨⟨⟨Z141,(R (R Z4666 u112 112) u124 124),Z141,Z141⟩,⟨(R Z967 u84 84),(R Z5544 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,(R Z7051 u52 52),Z1963,Z1963⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u7 Z342 7),Z4933,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2171,Z2171⟩,Z3527⟩,⟨⟨Z543,(R Z5110 u84 84),Z543,Z543⟩,⟨Z1564,(R Z5833 u124 124),Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R Z7499 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R u7 Z710 7),(R Z5275 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1793,Z1793⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7768 u28 28) u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4427 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z762,(R (R Z5433 u32 32) u96 96),Z762,Z762⟩,⟨Z1848,Z6895,Z1848,Z1848⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7821 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4813 u32 32) u96 96),Z247,Z247⟩,⟨Z1062,(R Z5581 u120 120),Z1062,Z1062⟩,⟨(R u71 Z2012 71),Z7147,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353⟩,⟨⟨(R u65 Z422 65),(R (R Z4983 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),(R Z5703 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2239 u108 108),Z7372,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3642⟩,⟨⟨(R Z596 u108 108),(R (R Z5146 u84 84) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),(R Z6443 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7623 u44 44) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4451 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z5476,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6933,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R (R (R Z7844 u44 44) u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4855,Z296,Z296⟩,⟨Z1090,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1090,Z1090⟩,⟨Z2055,(R (R Z7198 u44 44) u108 108),Z2055,Z2055⟩,Z3415⟩,⟨⟨(R u90 Z478 90),(R Z5027 u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1372,(R Z5748 u124 124),Z1372,Z1372⟩,⟨(R (R Z2346 u110 110) u125 125),Z7437,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3691⟩,⟨⟨Z641,(R (R (R Z5190 u84 84) u120 120) u124 124),Z641,Z641⟩,⟨Z1736,(R Z6729 u52 52),Z1736,Z1736⟩,⟨Z2651,(R (R Z7682 u44 44) u108 108),Z2651,Z2651⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z5514 u32 32) u96 96) u112 112),Z909,Z909⟩,⟨Z1924,(R (R Z6999 u28 28) u52 52),Z1924,Z1924⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),(R Z4904 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z7263 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470⟩,⟨⟨Z519,(R Z5069 u84 84),Z519,Z519⟩,⟨Z1469,(R (R Z5786 u120 120) u124 124),Z1469,Z1469⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7474,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R Z675 u46 46),(R (R Z5239 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1758,Z6798,Z1758,Z1758⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨Z178,(R Z4733 u84 84),Z178,Z178⟩,⟨Z973,(R Z5548 u120 120),Z973,Z973⟩,⟨(R (R Z1974 u110 110) u118 118),Z7069,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z362 71),Z4955,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5638 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7298,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3547⟩,⟨⟨Z547,(R (R (R Z5116 u32 32) u84 84) u96 96),Z547,Z547⟩,⟨(R u127 Z1594 127),(R (R Z5848 u112 112) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2548 121),(R (R Z7518 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R Z5294 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1799,Z6858,Z1799,Z1799⟩,⟨(R Z2771 u125 125),(R (R (R Z7792 u44 44) u52 52) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4432 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R (R Z5437 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1856,Z6909,Z1856,Z1856⟩,⟨(R u57 Z2939 57),(R Z7825 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4824 u124 124),Z270,Z270⟩,⟨Z1072,(R (R Z5588 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z7157,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375⟩,⟨⟨(R Z436 u89 89),(R (R Z4987 u32 32) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5715 u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2310,Z7383,Z2310,Z2310⟩,Z3649⟩,⟨⟨Z609,(R Z5159 u84 84),Z609,Z609⟩,⟨Z1717,(R (R Z6587 u44 44) u108 108),Z1717,Z1717⟩,⟨(R Z2634 u52 52),(R Z7633 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4456 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z5492 u112 112) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R (R Z6942 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7850 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4866 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u54 54),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7211 u44 44) u108 108),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R u90 Z482 90),(R Z5038 u112 112),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1384,(R Z5758 u120 120),Z1384,Z1384⟩,⟨Z2406,(R (R Z7451 u28 28) u52 52),Z2406,Z2406⟩,Z3710⟩,⟨⟨Z649,(R Z5220 u124 124),Z649,Z649⟩,⟨Z1743,Z6748,Z1743,Z1743⟩,⟨Z2657,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2657,Z2657⟩,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4562 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,(R (R (R Z5518 u32 32) u96 96) u120 120),Z922,Z922⟩,⟨Z1937,(R (R Z7027 u44 44) u108 108),Z1937,Z1937⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z334,(R (R Z4914 u84 84) u112 112),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨Z525,(R (R Z5100 u84 84) u124 124),Z525,Z525⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5800 u112 112) u124 124),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7482,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z683,(R (R Z5243 u32 32) u96 96),Z683,Z683⟩,⟨Z1762,Z6811,Z1762,Z1762⟩,⟨Z2735,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2735,Z2735⟩,Z4080⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4742,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5557 u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z7077,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z366 71),(R Z4964 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,(R (R Z5643 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2207,(R (R Z7303 u44 44) u108 108),Z2207,Z2207⟩,Z3591⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1600 u96 96),(R (R Z5860 u120 120) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2560,(R (R Z7557 u44 44) u108 108),Z2560,Z2560⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5305 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z6867 u52 52),Z1814,Z1814⟩,⟨Z2829,(R Z7801 u52 52),Z2829,Z2829⟩,(R (R Z4318 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4408,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z5421,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z6876 u52 52),Z1819,Z1819⟩,⟨(R u127 Z2866 127),(R Z7810 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4754 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5564 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z7121,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨Z387,Z4975,Z387,Z387⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2228,(R (R Z7339 u44 44) u108 108),Z2228,Z2228⟩,Z3603⟩,⟨⟨Z580,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z580,Z580⟩,⟨(R u65 Z1689 65),Z6043,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,(R Z7586 u52 52),Z2589,Z2589⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z5449,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1866 u108 108),Z6919,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2944 57),Z7834,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z289,(R (R Z4832 u32 32) u96 96),Z289,Z289⟩,⟨Z1077,(R (R Z5593 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2036,(R Z7172 u52 52),Z2036,Z2036⟩,Z3384⟩,⟨⟨(R Z461 u26 26),Z5006,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1358,Z5727,Z1358,Z1358⟩,⟨Z2332,(R (R Z7394 u44 44) u108 108),Z2332,Z2332⟩,Z3665⟩,⟨⟨Z628,(R (R Z5172 u84 84) u112 112),Z628,Z628⟩,⟨Z1726,(R (R Z6691 u44 44) u108 108),Z1726,Z1726⟩,⟨Z2643,(R Z7665 u52 52),Z2643,Z2643⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R Z5504 u124 124),Z877,Z877⟩,⟨Z1909,Z6976,Z1909,Z1909⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z322 71),(R Z4883 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R (R Z5611 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z7236 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨Z488,(R Z5049 u124 124),Z488,Z488⟩,⟨(R Z1391 u89 89),(R Z5768 u112 112),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2440,Z7463,Z2440,Z2440⟩,Z3733⟩,⟨⟨Z654,Z5231,Z654,Z654⟩,⟨Z1751,(R Z6762 u52 52),Z1751,Z1751⟩,⟨Z2662,Z7713,Z2662,Z2662⟩,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4650 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5538,Z961,Z961⟩,⟨Z1951,(R Z7036 u52 52),Z1951,Z1951⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7283 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3519⟩,⟨⟨Z538,(R Z5107 u84 84),Z538,Z538⟩,⟨(R u62 Z1520 62),(R (R Z5821 u112 112) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2522 57),(R Z7491 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3782⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5264,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,⟨Z2758,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z2758,Z2758⟩,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4423 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R Z5429 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6883 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2888,Z7818,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4771 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5573,Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337⟩,⟨⟨(R u1 Z402 1),(R (R Z4980 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5689 u112 112),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2236 u108 108),(R Z7357 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3632⟩,⟨⟨Z589,(R (R Z5141 u84 84) u112 112),Z589,Z589⟩,⟨(R u65 Z1698 65),(R (R Z6335 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7610 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4448 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5473,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),Z6926,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7839 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z293,(R (R (R Z4836 u32 32) u96 96) u124 124),Z293,Z293⟩,⟨Z1082,(R (R Z5598 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2047,Z7187,Z2047,Z2047⟩,Z3390⟩,⟨⟨(R u90 Z472 90),Z5016,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1364 u28 28),(R (R Z5736 u112 112) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7430 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z635,(R (R Z5181 u84 84) u124 124),Z635,Z635⟩,⟨Z1732,Z6725,Z1732,Z1732⟩,⟨Z2647,(R (R Z7674 u44 44) u108 108),Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4482,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z899 90),(R (R Z5511 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1920,(R Z6990 u52 52),Z1920,Z1920⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z327 71),(R Z4896 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5615 u32 32) u96 96) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3454⟩,⟨⟨Z514,(R Z5063 u84 84),Z514,Z514⟩,⟨Z1447,(R Z5777 u124 124),Z1447,Z1447⟩,⟨(R Z2449 u112 112),(R (R Z7470 u44 44) u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3739⟩,⟨⟨Z663,(R (R Z5236 u32 32) u96 96),Z663,Z663⟩,⟨Z1755,(R (R Z6789 u44 44) u108 108),Z1755,Z1755⟩,⟨Z2695,(R (R Z7727 u44 44) u108 108),Z2695,Z2695⟩,Z4036⟩⟩,⟨⟨⟨Z162,(R Z4685 u124 124),Z162,Z162⟩,⟨(R Z968 u84 84),Z5545,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7055,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z343 7),(R Z4934 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z7289 u44 44) u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3528⟩,⟨⟨Z544,(R Z5111 u84 84),Z544,Z544⟩,⟨(R Z1579 u63 63),(R (R Z5835 u120 120) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),(R (R Z7508 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R u7 Z713 7),(R Z5283 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,(R (R Z6846 u28 28) u52 52),Z1794,Z1794⟩,⟨(R (R Z2767 u118 118) u125 125),Z7777,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4429 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R (R Z5434 u32 32) u96 96),Z771,Z771⟩,⟨Z1850,Z6896,Z1850,Z1850⟩,⟨(R u57 Z2935 57),Z7822,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z267,Z4814,Z267,Z267⟩,⟨Z1064,(R Z5582 u124 124),Z1064,Z1064⟩,⟨(R u71 Z2013 71),(R (R Z7148 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3357⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5705 u120 120) u124 124),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2240 u108 108),Z7377,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3644⟩,⟨⟨(R Z597 u108 108),(R (R Z5150 u84 84) u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1704 65),Z6503,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7627 u44 44) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4453 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z5478 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6938,Z1893,Z1893⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7845 u44 44) u108 108),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z298,(R Z4857 u124 124),Z298,Z298⟩,⟨(R Z1098 u54 54),(R (R Z5602 u32 32) u96 96),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2057,Z7199,Z2057,Z2057⟩,Z3418⟩,⟨⟨Z479,(R Z5033 u120 120),Z479,Z479⟩,⟨Z1373,(R (R Z5750 u120 120) u124 124),Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R (R Z7440 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3696⟩,⟨⟨Z644,(R (R Z5209 u32 32) u96 96),Z644,Z644⟩,⟨Z1739,Z6737,Z1739,Z1739⟩,⟨Z2652,(R (R (R Z7683 u44 44) u52 52) u108 108),Z2652,Z2652⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z910 90),(R (R Z5515 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1925,Z7017,Z1925,Z1925⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z331 71),(R Z4907 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z7266,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3471⟩,⟨⟨Z520,(R (R Z5071 u84 84) u124 124),Z520,Z520⟩,⟨Z1472,(R Z5793 u120 120),Z1472,Z1472⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7475 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3759⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1759,(R (R Z6802 u44 44) u108 108),Z1759,Z1759⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z7746 u28 28) u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,Z4734,Z182,Z182⟩,⟨Z976,(R Z5549 u124 124),Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),Z7071,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z363 71),Z4956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z5639 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7299,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3550⟩,⟨⟨Z548,(R (R (R Z5117 u32 32) u84 84) u96 96),Z548,Z548⟩,⟨(R u127 Z1595 127),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2550 121),(R Z7520 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨(R u7 Z720 7),(R (R Z5296 u112 112) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R (R Z6859 u44 44) u108 108),Z1805,Z1805⟩,⟨Z2825,(R (R Z7793 u44 44) u108 108),Z2825,Z2825⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4434 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u32 32),(R (R Z5438 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1857,Z6911,Z1857,Z1857⟩,⟨(R u57 Z2940 57),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,(R (R Z4826 u32 32) u96 96),Z271,Z271⟩,⟨Z1073,(R (R Z5589 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u71 Z2021 71),Z7158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3376⟩,⟨⟨Z440,(R (R (R Z4988 u32 32) u96 96) u120 120),Z440,Z440⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5717,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2316 u46 46),(R (R Z7384 u44 44) u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3651⟩,⟨⟨Z620,(R (R Z5163 u84 84) u124 124),Z620,Z620⟩,⟨Z1718,(R (R Z6615 u44 44) u108 108),Z1718,Z1718⟩,⟨(R Z2635 u52 52),(R (R Z7639 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z5494,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R (R Z6955 u44 44) u108 108),Z1900,Z1900⟩,⟨Z3018,(R (R (R Z7851 u44 44) u52 52) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4870,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1103,Z1103⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7223 u44 44) u108 108),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3427⟩,⟨⟨(R u90 Z483 90),(R (R Z5040 u112 112) u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1385,(R Z5759 u124 124),Z1385,Z1385⟩,⟨Z2408,Z7454,Z2408,Z2408⟩,Z3712⟩,⟨⟨Z650,(R (R Z5222 u32 32) u96 96),Z650,Z650⟩,⟨Z1744,Z6749,Z1744,Z1744⟩,⟨Z2658,(R (R Z7695 u28 28) u52 52),Z2658,Z2658⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4584 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R (R (R Z5519 u32 32) u96 96) u124 124),Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7029 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4915 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z7276 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3505⟩,⟨⟨Z526,(R (R (R Z5102 u32 32) u84 84) u96 96),Z526,Z526⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5805 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7483 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,(R (R Z6814 u44 44) u108 108),Z1763,Z1763⟩,⟨(R Z2740 u54 54),(R (R Z7757 u28 28) u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4099⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4745,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5559 u112 112),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R (R Z7078 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z367 71),(R (R Z4966 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R (R (R Z5644 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨Z2209,Z7304,Z2209,Z2209⟩,Z3593⟩,⟨⟨Z574,(R (R (R Z5121 u32 32) u84 84) u96 96),Z574,Z574⟩,⟨Z1659,(R Z5864 u124 124),Z1659,Z1659⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R (R Z7562 u44 44) u52 52) u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3827⟩,⟨⟨(R u71 Z733 71),(R Z5308 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,Z6869,Z1815,Z1815⟩,⟨Z2832,Z7802,Z2832,Z2832⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4416 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z5423,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R (R Z6878 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u127 Z2868 127),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R Z5566 u112 112),Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R (R Z7124 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323⟩,⟨⟨(R u1 Z389 1),(R Z4976 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5661 u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2230,Z7340,Z2230,Z2230⟩,Z3611⟩,⟨⟨Z583,(R Z5133 u84 84),Z583,Z583⟩,⟨(R u65 Z1692 65),(R Z6095 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2590,Z2590⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4445 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5452 u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1867,Z6920,Z1867,Z1867⟩,⟨(R u57 Z2945 57),(R Z7835 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R (R Z4833 u32 32) u96 96),Z290,Z290⟩,⟨Z1078,(R (R Z5594 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2041,Z7173,Z2041,Z2041⟩,Z3385⟩,⟨⟨Z467,Z5007,Z467,Z467⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,⟨Z2334,(R (R Z7407 u44 44) u108 108),Z2334,Z2334⟩,Z3670⟩,⟨⟨Z629,(R (R (R Z5175 u84 84) u112 112) u120 120),Z629,Z629⟩,⟨Z1729,(R (R (R Z6695 u44 44) u52 52) u108 108),Z1729,Z1729⟩,⟨Z2644,Z7668,Z2644,Z2644⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z889 u26 26),(R (R Z5506 u120 120) u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,(R (R Z6978 u44 44) u108 108),Z1911,Z1911⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4887 u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5612 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R (R Z7244 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3443⟩,⟨⟨Z493,(R (R Z5054 u120 120) u124 124),Z493,Z493⟩,⟨(R Z1393 u89 89),(R Z5770 u112 112),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u127 Z2443 127),(R (R Z7464 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3735⟩,⟨⟨Z655,(R Z5232 u120 120),Z655,Z655⟩,⟨Z1752,Z6764,Z1752,Z1752⟩,⟨Z2663,(R (R Z7714 u44 44) u108 108),Z2663,Z2663⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4654 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z5540 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,Z7042,Z1954,Z1954⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4931,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R Z7285 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3521⟩,⟨⟨Z540,(R (R Z5108 u84 84) u112 112),Z540,Z540⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5826 u124 124),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u121 Z2535 121),Z7494,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z705,(R Z5266 u124 124),Z705,Z705⟩,⟨Z1788,(R (R Z6835 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2761,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2761,Z2761⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4425 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R (R Z5431 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6888,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7819 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4772,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5575 u124 124),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z7145,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨(R u65 Z415 65),(R (R Z4981 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5691 u112 112) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u108 108),(R (R Z7360 u28 28) u52 52),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3633⟩,⟨⟨(R Z594 u108 108),(R Z5144 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1700 65),Z6405,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7614 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4449 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z5474 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6927,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z7840 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,Z4840,Z294,Z294⟩,⟨Z1087,(R (R Z5599 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2050,Z7191,Z2050,Z2050⟩,Z3412⟩,⟨⟨Z473,(R Z5019 u124 124),Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5741 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7432 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3689⟩,⟨⟨Z637,(R (R Z5185 u84 84) u124 124),Z637,Z637⟩,⟨Z1734,Z6726,Z1734,Z1734⟩,⟨Z2648,(R (R Z7678 u44 44) u108 108),Z2648,Z2648⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),(R (R Z5512 u32 32) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1922,(R Z6996 u28 28),Z1922,Z1922⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z328 71),(R Z4899 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5617 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨Z515,(R Z5064 u84 84),Z515,Z515⟩,⟨Z1450,(R Z5781 u124 124),Z1450,Z1450⟩,⟨Z2463,Z7471,Z2463,Z2463⟩,Z3754⟩,⟨⟨Z664,(R (R Z5237 u32 32) u96 96),Z664,Z664⟩,⟨Z1756,(R Z6791 u52 52),Z1756,Z1756⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R (R Z7728 u44 44) u52 52) u108 108),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4687 u124 124),Z163,Z163⟩,⟨Z969,Z5546,Z969,Z969⟩,⟨(R Z1972 u110 110),Z7060,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u7 Z344 7),(R Z4935 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7292 u52 52),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z545,(R (R Z5113 u84 84) u124 124),Z545,Z545⟩,⟨Z1591,(R (R Z5841 u112 112) u124 124),Z1591,Z1591⟩,⟨(R u121 Z2544 121),(R Z7510 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩,⟨⟨(R u7 Z714 7),Z5288,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,(R (R Z6852 u44 44) u108 108),Z1796,Z1796⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7780 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4430 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,(R (R Z5435 u32 32) u96 96),Z773,Z773⟩,⟨Z1851,(R (R Z6897 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u57 Z2936 57),(R (R Z7823 u44 44) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z268,Z4816,Z268,Z268⟩,⟨Z1067,(R (R Z5584 u120 120) u124 124),Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R Z7150 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R (R Z4985 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5711,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2241,(R (R Z7379 u44 44) u108 108),Z2241,Z2241⟩,Z3645⟩,⟨⟨(R Z598 u108 108),(R (R Z5154 u84 84) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1706,(R (R Z6519 u44 44) u108 108),Z1706,Z1706⟩,⟨Z2613,(R (R (R Z7628 u44 44) u52 52) u108 108),Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4454 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5479 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6940,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7848 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1100 u54 54),(R (R Z5603 u32 32) u96 96),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2069,(R Z7200 u52 52),Z2069,Z2069⟩,Z3422⟩,⟨⟨(R u90 Z480 90),(R Z5034 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1375,(R Z5754 u112 112),Z1375,Z1375⟩,⟨Z2401,(R Z7442 u52 52),Z2401,Z2401⟩,Z3707⟩,⟨⟨Z646,Z5214,Z646,Z646⟩,⟨Z1740,(R (R Z6744 u44 44) u108 108),Z1740,Z1740⟩,⟨Z2655,(R (R Z7684 u44 44) u108 108),Z2655,Z2655⟩,Z3958⟩⟩,⟨⟨⟨Z87,(R Z4548 u124 124),Z87,Z87⟩,⟨(R Z913 u84 84),(R (R Z5516 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R (R Z7018 u44 44) u108 108),Z1928,Z1928⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z7267,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3495⟩,⟨⟨Z522,(R (R (R Z5089 u32 32) u84 84) u96 96),Z522,Z522⟩,⟨Z1487,(R Z5794 u124 124),Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7479 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z679,(R (R Z5241 u32 32) u96 96),Z679,Z679⟩,⟨Z1760,(R Z6804 u52 52),Z1760,Z1760⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7749 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z4738 u32 32) u96 96),Z185,Z185⟩,⟨Z982,(R Z5552 u112 112),Z982,Z982⟩,⟨(R (R Z1976 u110 110) u118 118),Z7074,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z364 71),Z4958,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R (R (R Z5640 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨Z2189,Z7300,Z2189,Z2189⟩,Z3572⟩,⟨⟨Z551,(R (R (R Z5118 u32 32) u84 84) u96 96),Z551,Z551⟩,⟨(R u127 Z1597 127),(R Z5855 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2551 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨(R u7 Z722 7),(R Z5301 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R Z6861 u52 52),Z1808,Z1808⟩,⟨Z2826,Z7798,Z2826,Z2826⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4435 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R (R Z5439 u32 32) u96 96),Z785,Z785⟩,⟨Z1860,Z6912,Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R (R Z7829 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z286,(R (R Z4827 u32 32) u96 96),Z286,Z286⟩,⟨Z1074,(R (R Z5590 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u71 Z2022 71),(R (R Z7159 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3378⟩,⟨⟨Z447,(R (R (R Z4989 u32 32) u96 96) u124 124),Z447,Z447⟩,⟨Z1341,(R Z5718 u112 112),Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R (R Z7388 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3656⟩,⟨⟨Z621,(R (R Z5165 u84 84) u112 112),Z621,Z621⟩,⟨Z1720,(R (R Z6639 u44 44) u108 108),Z1720,Z1720⟩,⟨(R Z2637 u52 52),(R Z7641 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z859 u89 89),(R Z5497 u124 124),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1902,(R Z6957 u52 52),Z1902,Z1902⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),(R Z4874 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R Z5608 u32 32) u96 96),Z1105,Z1105⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7225 u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3428⟩,⟨⟨Z484,Z5042,Z484,Z484⟩,⟨Z1386,Z5764,Z1386,Z1386⟩,⟨(R Z2427 u63 63),Z7456,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3713⟩,⟨⟨Z651,Z5225,Z651,Z651⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,⟨Z2659,(R Z7696 u28 28),Z2659,Z2659⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4594 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5532,Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7031 u44 44) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z4917 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5626 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z7278,Z2131,Z2131⟩,Z3509⟩,⟨⟨Z529,(R Z5104 u84 84),Z529,Z529⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5809 u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2516 57),(R (R (R Z7484 u44 44) u52 52) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3776⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1764,(R Z6816 u52 52),Z1764,Z1764⟩,⟨(R Z2741 u54 54),(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4748 u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1023,Z5560,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7080 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317⟩,⟨⟨(R u71 Z368 71),Z4969,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1201,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1201,Z1201⟩,⟨(R Z2212 u44 44),Z7306,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3595⟩,⟨⟨Z575,(R (R (R Z5122 u32 32) u84 84) u96 96),Z575,Z575⟩,⟨(R u1 Z1663 1),(R (R Z5869 u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7578 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3828⟩,⟨⟨(R u71 Z736 71),(R (R Z5310 u120 120) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,(R (R Z6870 u44 44) u108 108),Z1816,Z1816⟩,⟨(R Z2851 u63 63),(R (R Z7804 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30420 ok30420)
