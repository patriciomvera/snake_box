import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s41180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 7674701293364533772296) (lf 90117)) (node (lf 123708011454621) (lf 105562444988480) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 7527046293573482151976) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 918839882200711232) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 92918464454789) (lf 3227973) (lf 7674728317161321299980) (lf 92918464454789)) (node (lf 57727112241189) (lf 123154362990688) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 7084360466799689891884) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892579) (lf 139646433263688) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3187075) (lf 7674755344256643710998) (lf 14026940557)) (node (lf 12819226791) (lf 918833285130780696) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 7084369478396991160372) (lf 62128917192781) (lf 62128917192781)) (node (lf 108807751488355205487591464) (lf 131949449314404) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214797321) (lf 92368037249064) (lf 972886377069330480) (lf 2214797321)) (node (lf 4362510361) (lf 119854821228568) (lf 4362510361) (lf 4362510361)) (node (lf 119311441748119) (lf 1035926877187637300) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 1103512763743715396) (lf 679987) (lf 679987)))) (node (node (node (lf 1138823) (lf 3375389) (lf 8560226073697495678984) (lf 1138823)) (node (lf 15235063971) (lf 1144019867529101376) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 819747495990444072) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034719) (lf 8265105220901695832128) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 42334217805837) (lf 3375445) (lf 7969687075554907602964) (lf 42334217805837)) (node (lf 7046766601) (lf 131950456012912) (lf 7046766601) (lf 7046766601)) (node (lf 13893198019) (lf 7896026213243641315372) (lf 13893198019) (lf 13893198019)) (node (lf 57731273252903) (lf 112158239916108) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 94567328481304) (lf 8191246166121964421146) (lf 12013756563)) (node (lf 12550840499) (lf 1035927976698888216) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 864790089333997620) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 130857051963562) (lf 1103463281961631756) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 981886983818403978) (lf 94567060668460) (lf 8191327250706466537534) (lf 981886983818403978)) (node (lf 1414162721943142426) (lf 7084306414808068325404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076770979996205891734) (lf 8265006136212335362102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 7969624018563054534664) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 7674512144379207122956) (lf 1409392645)) (node (lf 99517413531813) (lf 9329115208) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687883331) (lf 918826688061177896) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699612375) (lf 963882476215304264) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 139275) (lf 3375457) (lf 7674737328758622568468) (lf 139275)) (node (lf 12550774955) (lf 774711497837576216) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 864785694508711980) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805726941383) (lf 1144030862041350228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 810733704834072708) (lf 119856096296984) (lf 8781623044573571514400) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 105561169854488) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8043744303020015894674) (lf 1035926877187407924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114734831) (lf 1103512760522489876) (lf 17114734831) (lf 17114734831))) (node (node (lf 121506572230805) (lf 1035926879402246196) (lf 8191327260602071187536) (lf 121506572230805)) (node (lf 96114251527134608856891438) (lf 7084369465202851627036) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 53332287332377) (lf 918834386253217846) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264484952) (lf 7969669054559328321544) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 188423) (lf 3227961) (lf 7453178237092054122508) (lf 188423)) (node (lf 88859811120685952352403462) (lf 981902375571374166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8043744278822639026216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401054597152) (lf 117654455763016) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1433735) (lf 3285391) (lf 8781397859094644441110) (lf 1433735)) (node (lf 95119165653132) (lf 864785690750451736) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 918828890037256236) (lf 7449731143) (lf 7449731143)) (node (lf 62129454243913) (lf 1008926171352268890) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 100065692762246) (lf 85771235688476) (lf 8560172046994641551398) (lf 100065692762246)) (node (lf 1107989974220161190) (lf 112158239719448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 954862085102796852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 1103486373450989606) (lf 7584211025) (lf 7584211025))) (node (node (lf 6375596059) (lf 1035927976698888203) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287689398) (lf 954848890963263516) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 52232909840411) (lf 1035927977907241014) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203706269886) (lf 738665108900970504) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 7453367386077380771848) (lf 155659)) (node (lf 123158188531868) (lf 105559827677191) (lf 123158188531868) (lf 123158188531868)) (node (lf 13624713411) (lf 774711501595705384) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 105559827742784) (lf 14832853149) (lf 14832853149))) (node (node (lf 92368171745412) (lf 3260743) (lf 8560262104693537964044) (lf 92368171745412)) (node (lf 2751782921) (lf 126450683117579) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 1144046255204073544) (lf 1859747) (lf 1859747))) (node (node (lf 936836693155217544) (lf 3383707) (lf 8560262110191096102934) (lf 936836693155217544)) (node (lf 35737416605737) (lf 1008905279020367896) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901350691461298487312) (lf 7896026217641687826484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957033582760) (lf 1144040757646000230) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1269787) (lf 1080956277062172683) (lf 1044949469739221040) (lf 1269787)) (node (lf 8120606745) (lf 123153356161048) (lf 8120606745) (lf 8120606745)) (node (lf 119311441649815) (lf 1035926878395613236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 1103512764146368586) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204363) (lf 3522845) (lf 8560289124092278980616) (lf 1204363)) (node (lf 12013887651) (lf 116557292929096) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 819747499211669544) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701855) (lf 981890278594658368) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 112709673787525) (lf 3490133) (lf 7305631310497920057364) (lf 112709673787525)) (node (lf 128104447385737) (lf 774704900767711256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 819749698234925100) (lf 1679437) (lf 1679437)) (node (lf 108203214755541699262988326) (lf 9372026965513663807564) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 29139004497941) (lf 100064886702104) (lf 8560262112390119358490) (lf 29139004497941)) (node (lf 12282388643) (lf 864793387331960856) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 827469) (lf 1103512759985618956) (lf 827469) (lf 827469))) (node (node (lf 18143888236565) (lf 819754091852234763) (lf 7969885260326791331908) (lf 18143888236565)) (node (lf 104466155454634) (lf 6715389547731715719196) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348821) (lf 864791192066850870) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 6272559592575707807752) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8781316788803793485836) (lf 9463472261)) (node (lf 810742502202319010) (lf 1035940071326973963) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 98531217821732469624815622) (lf 92365688209448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144037465621479638) (lf 1035940071326974024) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 253963) (lf 3514795) (lf 7969930269934786052116) (lf 253963)) (node (lf 1417261) (lf 92363808899096) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 963864884029227052) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9076870068535266394310) (lf 1008923970986836054) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230220957683957892) (lf 123154631229464) (lf 7969759141945038684196) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 117653516124184) (lf 4228309015) (lf 4228309015)) (node (lf 1531272257522516036) (lf 7822338320538517733428) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192058063) (lf 1103489671583268896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 121506572181645) (lf 98965375615028) (lf 8781650096957661364312) (lf 121506572181645)) (node (lf 96114251522628260181950494) (lf 7896071240443822080028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526963769417) (lf 8265096208204882935862) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 6272586614173472079880) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1237127) (lf 3391803) (lf 7231844329804901122060) (lf 1237127)) (node (lf 127005338443943) (lf 117656804851798) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 981877085797302312) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025113761) (lf 1008926169741606984) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3359091) (lf 7305766419586253045782) (lf 1187857)) (node (lf 3288719399) (lf 963864884028997656) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 8043744281021662281772) (lf 14966989007) (lf 14966989007)) (node (lf 57731273269289) (lf 1035947769116541018) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13745439023113) (lf 85770967646236) (lf 8560226090190170095654) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1008922871206674456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 963869283015376948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856716849) (lf 134703328297008) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1318945) (lf 1144014369970962486) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1008892085149630492) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 864793389747929146) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 8560172030501967134728) (lf 548883)) (node (lf 2617548835) (lf 1035933476472012864) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 810740296735686696) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045))) (node (node (lf 221195) (lf 3195211) (lf 7674521155976508391444) (lf 221195)) (node (lf 26940786647049) (lf 9329115236) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256454401242972170) (lf 8855247897879028072492) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7047258181) (lf 8043744298613848326220) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422740499) (lf 3539327) (lf 7231844337501482516506) (lf 3422740499)) (node (lf 91882494649641645491191824) (lf 98964099989528) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353743) (lf 8855256909476329340980) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040878283) (lf 1103472077786349576) (lf 16040878283) (lf 16040878283))) (node (node (lf 85232590831888008332066826) (lf 819749699509993516) (lf 1044957166320730160) (lf 85232590831888008332066826)) (node (lf 8120508441) (lf 8053882904) (lf 8120508441) (lf 8120508441)) (node (lf 118211661586583) (lf 7084387493895012302902) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597587) (lf 3293473) (lf 6051198665889813790732) (lf 1597587)) (node (lf 29140078370853) (lf 123151745351691) (lf 29140078370853) (lf 29140078370853)) (node (lf 112163408068740) (lf 864783492264230952) (lf 112163408068740) (lf 112163408068740)) (node (lf 105785658223678075989245982) (lf 1035933474257403968) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 95118293049477) (lf 3359067) (lf 936830091722620948) (lf 95118293049477)) (node (lf 127554691580040) (lf 85766739034136) (lf 127554691580040) (lf 127554691580040)) (node (lf 42336231399437) (lf 837764095402262572) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726957799) (lf 963886876543598676) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46732801187861) (lf 105562444922904) (lf 7969849211738563002400) (lf 46732801187861)) (node (lf 1482805) (lf 105557948629016) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 864790092555223092) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 134700106907668) (lf 1957999) (lf 1957999))) (node (node (lf 10477894764999764770828) (lf 98965375221812) (lf 8191327254005001420868) (lf 10477894764999764770828)) (node (lf 855786745484361882) (lf 6715425576528734748700) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287348809) (lf 963870381587365942) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783975) (lf 7969660047360073564168) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 3260721) (lf 7969669056758351577100) (lf 10000375941)) (node (lf 810742502202318980) (lf 963886877550231636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486173379) (lf 1144006672785145896) (lf 127007486173379) (lf 127007486173379)) (node (lf 1843297) (lf 963886874261880904) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 3457381) (lf 8560262109091584475156) (lf 647215)) (node (lf 24741897609229) (lf 1008898681950502936) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1035922479140896812) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266164902) (lf 117655798054998) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836387863) (lf 126453166161944) (lf 8560262117887677497380) (lf 47830836387863)) (node (lf 105015642841255) (lf 126450682888216) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530389) (lf 8855355988668131672116) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 1103512761327796256) (lf 17114718439) (lf 17114718439))) (node (node (lf 990878240020267148) (lf 864791188308672523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691372719) (lf 85768618442780) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622509781) (lf 8855419040162426601526) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884026638398) (lf 7231844327605877866504) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 22541666164741) (lf 3162431) (lf 8560027917512914272268) (lf 22541666164741)) (node (lf 8486285992611741450374) (lf 119856096378970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 1080956277062664232) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709622460577) (lf 1144034160575987784) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731785) (lf 3252619) (lf 7305793441184017317910) (lf 2214731785)) (node (lf 4228243499) (lf 1035922479140667416) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 981879284820557868) (lf 16040714443) (lf 16040714443)) (node (lf 66527500738633) (lf 1080987063388242016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48930482233367) (lf 864783496492089384) (lf 1044928579018031146) (lf 48930482233367)) (node (lf 8120623157) (lf 1144030862041055256) (lf 8120623157) (lf 8120623157)) (node (lf 48934106488855) (lf 8265123228703135580212) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 1103489673596534846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53330676293661) (lf 954865384912748602) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 1035913684256079900) (lf 4362477601) (lf 4362477601)) (node (lf 121510733373595) (lf 1080966172667084858) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 765686706665242632) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 8560181037701221892104) (lf 1138821)) (node (lf 6644097059) (lf 1080969472745799744) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 8855247895680004816936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 8265096213702441074752) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3211601) (lf 693635709696950292) (lf 1269899)) (node (lf 57727112224777) (lf 126451891093515) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221763) (lf 7084369473998944649260) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 1008918473428697164) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 85771235328024) (lf 7969849208440028119066) (lf 14161191059)) (node (lf 3691421747) (lf 100060390408216) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 837768491569725492) (lf 132506252353681) (lf 132506252353681)) (node (lf 15973761226) (lf 1103490769484300296) (lf 15973761226) (lf 15973761226))) (node (node (lf 120409073885339) (lf 918828891312324652) (lf 8560172060188781084734) (lf 120409073885339)) (node (lf 34638576050203) (lf 131949449314328) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116066455) (lf 864791188845625398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019663920054450) (lf 630578717843881992) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 872488965) (lf 3227943) (lf 7010429357724455305228) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 126452897726536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8486367057400671240232) (lf 1630279) (lf 1630279)) (node (lf 123710025162959) (lf 1035933475465379904) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 7453367392674450538516) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 85768618082328) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 7527136367765052981292) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608413863) (lf 1080980466318475348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 99516339626117) (lf 116557292929048) (lf 7969885240535582031904) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 1008911876090232856) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 963869282075738164) (lf 14430134467) (lf 14430134467)) (node (lf 13503584177088541343790) (lf 1103492969312894996) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1279039888305586188) (lf 981883683873701940) (lf 8191327255104513048646) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 810733701544968220) (lf 69823350956087) (lf 69823350956087)) (node (lf 48934106505241) (lf 1080963973643829302) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 7010438362724686807048) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 693631311650439180) (lf 13221666949)) (node (lf 56628540203047) (lf 1035944471588290644) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 8855355982071061905448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 53332287299617) (lf 116556286296136) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433745) (lf 3342701) (lf 8560009908611962896406) (lf 1433745)) (node (lf 95119232770189) (lf 1144006672784883736) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8043699245025388494892) (lf 5302214727) (lf 5302214727)) (node (lf 66527500755045) (lf 1080981566367072342) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546404981246148614) (lf 139647037456408) (lf 7305766428382346068006) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 954875276826345496) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 8043735278220454035508) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718383) (lf 1103492970386636836) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228128799) (lf 954863185889493046) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 7896161312436369653788) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564376788) (lf 1080963973644058678) (lf 14564376788) (lf 14564376788)) (node (lf 140203773386943) (lf 8191075019440519381000) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 936825693676109836) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 1144034161180262490) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 1080956277599633448) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976446263456) (lf 1144037459110920264) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5436088337) (lf 3449251) (lf 8560172038198548529174) (lf 5436088337)) (node (lf 7449600047) (lf 819754091852234776) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1144008871808630828) (lf 1712209) (lf 1712209)) (node (lf 66528037642281) (lf 1080987063925211232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 18143619751945) (lf 954855489039663144) (lf 891820483057057840) (lf 18143619751945)) (node (lf 3691323417) (lf 117655797940248) (lf 3691323417) (lf 3691323417)) (node (lf 103367511432038939215151174) (lf 1008905279289163828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175136976) (lf 1103492972534120516) (lf 16175136976) (lf 16175136976))) (node (node (lf 87046201075363972919820304) (lf 102263642062906) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567392) (lf 6715389554328785485864) (lf 12953567392) (lf 12953567392)) (node (lf 999920078253867210) (lf 102262635266106) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 972852292208689160) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 7969849198544423469064) (lf 155653)) (node (lf 123708011454609) (lf 918839886160166976) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 7822194198753371848744) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 954868679756546112) (lf 15101305051) (lf 15101305051))) (node (node (lf 756683911430455428) (lf 3162439) (lf 7969876222341210996748) (lf 756683911430455428)) (node (lf 3288670247) (lf 123154631426144) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 810742495758942252) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007363) (lf 1080990361923141704) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3219847) (lf 7969930271034297679894) (lf 10805715081)) (node (lf 16040452263) (lf 954862082686615576) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 819754093060210740) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789404841) (lf 1144046255204073572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48930482233353) (lf 92368305684520) (lf 936859778536783920) (lf 48930482233353)) (node (lf 8120705077) (lf 1144034160575987736) (lf 8120705077) (lf 8120705077)) (node (lf 122610110881991) (lf 1080962874132430900) (lf 122610110881991) (lf 122610110881991)) (node (lf 1666396739890462770) (lf 1103492972668338246) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1204359) (lf 3391773) (lf 8191327221019652587528) (lf 1204359)) (node (lf 11476983971) (lf 1144019867797536832) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7527091329569755938856) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690001999) (lf 963875880085143616) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 6272613642368306118676) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 131950724448368) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698537163) (lf 8043600165833586163756) (lf 14698537163) (lf 14698537163)) (node (lf 56631493189671) (lf 1144026463994675276) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14161240211) (lf 98965106622488) (lf 7969930273233320935450) (lf 14161240211)) (node (lf 12148170915) (lf 1080963973643681816) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898670224) (lf 7527136372163099492404) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 925797) (lf 1103473177566429196) (lf 925797) (lf 925797))) (node (node (lf 8043618171440365453450) (lf 94567329103916) (lf 8560262132181328658494) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 8264898035527627112476) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 864791190724673590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 5534689829625983565832) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 7969660049559096819724) (lf 2483134469)) (node (lf 95119098552453) (lf 139647037456456) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687948871) (lf 954855485617012776) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699612367) (lf 981896874993221704) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 253969) (lf 3408225) (lf 7969885233938512265236) (lf 253969)) (node (lf 12550791339) (lf 810740295393411096) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 9371810775139363586092) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805726941351) (lf 981902373222563926) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 954848892909928580) (lf 123151744958471) (lf 8560289137286418513952) (lf 954848892909928580)) (node (lf 134152566636692) (lf 1144019866924613656) (lf 134152566636692) (lf 134152566636692)) (node (lf 1744981) (lf 1080962874132201524) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 1103472079396962336) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521223348365) (lf 1035926877187244043) (lf 8560262142076933308496) (lf 88521223348365)) (node (lf 96114251527134608856891422) (lf 819740898920677404) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 66526426865737) (lf 8855355989767643299894) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 8191029983444245594120) (lf 2007261) (lf 2007261)))) (node (node (node (lf 319495) (lf 3277113) (lf 7969687071156861091852) (lf 319495)) (node (lf 100616656707747) (lf 1008923973335646294) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933166964805) (lf 8265105207707556298792) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212113) (lf 1080981565829988424) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695879) (lf 3309935) (lf 7969759134248457289750) (lf 1695879)) (node (lf 11611177100) (lf 94562832187416) (lf 11611177100) (lf 11611177100)) (node (lf 7449862223) (lf 9371864818334892130348) (lf 7449862223) (lf 7449862223)) (node (lf 62129454243881) (lf 1080983764853358682) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117657878806662) (lf 954848891969896476) (lf 7969885243834116915238) (lf 117657878806662)) (node (lf 1107989974220161174) (lf 1144026463994478616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406036) (lf 9371900851529957670964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 1103489671985922086) (lf 7584210993) (lf 7584210993))) (node (node (lf 4228112407) (lf 1080963975187660854) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287689390) (lf 9371900838335818137628) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1558297154224275530) (lf 1080963974181027894) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148553160883421374) (lf 8560027915313891016712) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 7674728314962298044424) (lf 286731)) (node (lf 1008911880453062800) (lf 105562176782400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 774711502937882664) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 1035933474257174592) (lf 15101305045) (lf 15101305045))) (node (node (lf 92368641532038) (lf 3293511) (lf 8560289126291302236172) (lf 92368641532038)) (node (lf 7046766631) (lf 126453166162020) (lf 7046766631) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 8043591158634331406380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258211) (lf 139646433427528) (lf 7047258211) (lf 7047258211))) (node (node (lf 1204243) (lf 3408255) (lf 8781650060673777647638) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 98962757812248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901350691461298454544) (lf 8264961099116549947444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15638249640) (lf 1144046255204139120) (lf 15638249640) (lf 15638249640))) (node (node (lf 50031738724379) (lf 92368037412904) (lf 999917870841004080) (lf 50031738724379)) (node (lf 4362412057) (lf 1144037459110920216) (lf 4362412057) (lf 4362412057)) (node (lf 135804250415255) (lf 9371981916323250487348) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 1103503968992739416) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335435) (lf 3178785) (lf 5534689831825006821388) (lf 1335435)) (node (lf 15235113123) (lf 117656804573256) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825364451415) (lf 981890279936835648) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 95118293082253) (lf 3539285) (lf 7969714097152671875092) (lf 95118293082253)) (node (lf 92919873962120) (lf 810733698323546136) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921925) (lf 9371765739143089799212) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777123) (lf 1144026463994839116) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46731190542357) (lf 102263641554968) (lf 8560289133987883630618) (lf 46731190542357)) (node (lf 12282388627) (lf 102259413696536) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 864790091213045812) (lf 6107603027) (lf 6107603027)) (node (lf 827437) (lf 1103469879568367636) (lf 827437) (lf 827437))) (node (node (lf 18143888236557) (lf 864790093561856052) (lf 8560181070686570725444) (lf 18143888236557)) (node (lf 104466155454618) (lf 774704902646890524) (lf 104466155454618) (lf 104466155454618)) (node (lf 48934106603593) (lf 9371810780636921724982) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 7231790284410349322248) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 7231799293808627335180) (lf 10000343173)) (node (lf 774711505958748292) (lf 1080976068271767559) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 1035920280117641256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144037465621479630) (lf 1080976068271767624) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 647179) (lf 3539297) (lf 8560226080294565445652) (lf 647179)) (node (lf 26941055131685) (lf 918826688060915736) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 981879282807144492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9076870068535266394278) (lf 1008923972329013334) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 954862087519248516) (lf 9060515864) (lf 8560054952304818077732) (lf 954862087519248516)) (node (lf 3691307031) (lf 119852807815192) (lf 3691307031) (lf 3691307031)) (node (lf 1531272257522515988) (lf 7896125296833490157620) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192058031) (lf 1103490771094913056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 720662262378037388) (lf 1144013270459334708) (lf 8781695132953935151192) (lf 720662262378037388)) (node (lf 106115691405495) (lf 864776897073512476) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287234073) (lf 8855392018564662329398) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 7674539163777948139528) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1368199) (lf 3440955) (lf 7305631306099873546252) (lf 1368199)) (node (lf 127005875314855) (lf 117657073287254) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 8855446054063609479208) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961617) (lf 119853479051336) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1140957193) (lf 3391859) (lf 7969849206241004863510) (lf 1140957193)) (node (lf 4228259887) (lf 981879282806915096) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 963864884968865836) (lf 16040730831) (lf 16040730831)) (node (lf 66528037642341) (lf 9371981937213971415130) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677910037) (lf 85771236081692) (lf 8191327237512327004198) (lf 1677910037)) (node (lf 4362526773) (lf 116554944118808) (lf 4362526773) (lf 4362526773)) (node (lf 1761367) (lf 8486466143189543338036) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 134703462531120) (lf 7584161873) (lf 7584161873))) (node (node (lf 35736342732825) (lf 1144014370239397942) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592305) (lf 1008892086491807772) (lf 4362592305) (lf 4362592305)) (node (lf 12765570287405265141786) (lf 864793391090106426) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 7969741112153366380552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 7674737322161552801800) (lf 548899)) (node (lf 2885984291) (lf 1035933474257109003) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7527082322370501181480) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 7896125303430559924288) (lf 14832803997) (lf 14832803997))) (node (node (lf 352267) (lf 3244363) (lf 7969669061156398088212) (lf 352267)) (node (lf 57727649128485) (lf 1080990361923141643) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175256455500754599946) (lf 810742498980167724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731139018789) (lf 963882477154910284) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 9060286475) (lf 7305631313796454940698) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 1144013269854748696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353741) (lf 819754096281436212) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040878251) (lf 134699301601288) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590957989897410068490) (lf 864785695515344940) (lf 7305793463174249873470) (lf 85232590957989897410068490)) (node (lf 11511056562061215858712) (lf 139646433263640) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 135804653068487) (lf 837769591081353270) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 5903588682303826657288) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 3227941) (lf 6124985642184786214924) (lf 1597603)) (node (lf 55528357437477) (lf 123154631229512) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561454579844) (lf 7527136365566029725736) (lf 116561454579844) (lf 116561454579844)) (node (lf 123710025195735) (lf 1080969471202197568) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552835717) (lf 3391835) (lf 972858889278455828) (lf 112711552835717)) (node (lf 127554691563656) (lf 954848888546885656) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436448837) (lf 837764096744439852) (lf 5436448837) (lf 5436448837)) (node (lf 131407277777095) (lf 8265123246295321624660) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516339626131) (lf 9060286488) (lf 8560145022098342395936) (lf 99516339626131)) (node (lf 3557187621) (lf 918839882200645656) (lf 3557187621) (lf 3557187621)) (node (lf 14295916739) (lf 9371810779537410097204) (lf 14295916739) (lf 14295916739)) (node (lf 69826572574799) (lf 1103486372243030036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1279039888305635348) (lf 954862086109429812) (lf 8560262135479863541828) (lf 1279039888305635348)) (node (lf 1564735) (lf 7084360458003596869660) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 981884780365283382) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 5903633718300100444168) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 8191029985643268849676) (lf 11074117765)) (node (lf 1368103) (lf 963886877818667092) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 7822338313941447966760) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018385) (lf 1008922871206674504) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3457383) (lf 7010483406417541988374) (lf 81605370723245044590002182)) (node (lf 3020251149) (lf 92365687947288) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 1080958476085690412) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 1144031961552814166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47832447000599) (lf 131950724382744) (lf 936839987327270950) (lf 47832447000599)) (node (lf 105015642841239) (lf 131948912115736) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330785989) (lf 918833288083767348) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040911055) (lf 1103473179177041956) (lf 16040911055) (lf 16040911055))) (node (node (lf 990879889489035404) (lf 864791193341919286) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200686117047) (lf 1080949679992668188) (lf 140200686117047) (lf 140200686117047)) (node (lf 123159866687700) (lf 981884782378696758) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310388959) (lf 7305631303900850290696) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40133852209157) (lf 3244351) (lf 8191102043237306908684) (lf 40133852209157)) (node (lf 8486322021408760414342) (lf 1035947767908483083) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 92367030616104) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 123152013983816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473609) (lf 3375481) (lf 7453367393773962166294) (lf 3288473609)) (node (lf 7449468971) (lf 1080958476085461016) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1008900882584829996) (lf 14966972615) (lf 14966972615)) (node (lf 66527500738601) (lf 123153356193888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1677910025) (lf 864783491727163403) (lf 8191327239711350259754) (lf 1677910025)) (node (lf 4362526761) (lf 981902372551442456) (lf 4362526761) (lf 4362526761)) (node (lf 47834326425623) (lf 981883681524891700) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175186152) (lf 1103490773108179006) (lf 16175186152) (lf 16175186152))) (node (node (lf 53330676293657) (lf 981886982677020730) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 1080949680529866780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 102262635036730) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 7969759126551875895304) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 7674755336560062316552) (lf 1204357)) (node (lf 11208532131) (lf 1080969473014235200) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 810740299956912168) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 954868680830386240) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3244369) (lf 7010456383720266088468) (lf 1400971)) (node (lf 3288670217) (lf 126453166309478) (lf 3288670217) (lf 3288670217)) (node (lf 13758980291) (lf 819749695013699628) (lf 13758980291) (lf 13758980291)) (node (lf 57731273482311) (lf 8855446073854818779212) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10403111059) (lf 92368036757528) (lf 7969876230037792391194) (lf 10403111059)) (node (lf 3959857203) (lf 918834384642424856) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670284) (lf 8264979113515059462196) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 15973761194) (lf 1103492968507588616) (lf 15973761194) (lf 15973761194))) (node (node (lf 120409073868947) (lf 1008900883591462956) (lf 7674737351848366751806) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 139646433427480) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571270) (lf 7527136373262611120182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007253) (lf 7231754255613330292744) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 95119098552483) (lf 126450682888203) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834058006599) (lf 8855301938875533361192) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202833862871) (lf 1080969471739166784) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 7674728321559367811092) (lf 7527046280383705464964)) (node (lf 10994520702000933650442) (lf 1080949679992307736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 864785693166534700) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143526599) (lf 116556286427220) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525670533) (lf 116557561364504) (lf 8191246169420499304480) (lf 117108525670533)) (node (lf 99517816152213) (lf 105559827677208) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 981883680853655604) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 1103496267847827476) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88521223397525) (lf 1008905281637974068) (lf 8560262136579375169606) (lf 88521223397525)) (node (lf 69823350956063) (lf 8855247889082935050268) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526426882073) (lf 100063611781174) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 7231799291609604079624) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 7010456379322219577356) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1035944469373550603) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 918826691014000680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457315920) (lf 1144030862041055304) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695889) (lf 3162479) (lf 7305658333195195957270) (lf 1695889)) (node (lf 95119165653132) (lf 810742494416699416) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989323) (lf 8265060173910305767468) (lf 6375989323) (lf 6375989323)) (node (lf 57731273498697) (lf 9372026971011221946454) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546408279848181766) (lf 139647305891864) (lf 7969849215037097885734) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 1008918473160097816) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237781) (lf 8265096207105371308084) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452495) (lf 1103500666968145956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6375612447) (lf 963870384875814966) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866543) (lf 8043735265026314502172) (lf 140200551866543) (lf 140200551866543)) (node (lf 15034163414) (lf 100063612010550) (lf 15034163414) (lf 15034163414)) (node (lf 140204243271902) (lf 8560009900915381501960) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 972854491231944716) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 123154362826848) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 1144006672785539112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013430876934635680) (lf 126450683117640) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5436219409) (lf 3473785) (lf 7674737329858134196246) (lf 5436219409)) (node (lf 11745452199) (lf 837768490630152216) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 1035922480349102124) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129453998121) (lf 1144037459111116896) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214797333) (lf 963862688294420520) (lf 936856480001851440) (lf 2214797333)) (node (lf 8120623145) (lf 1144031961552699416) (lf 8120623145) (lf 8120623145)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 1103496271069052996) (lf 974931) (lf 974931))) (node (node (lf 87046201075363972919787536) (lf 1144016569262653498) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953567392) (lf 6862963506918730334248) (lf 12953567392) (lf 12953567392)) (node (lf 999920078253867162) (lf 1144016568390025274) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 1044909887320358920) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 8560145008904202862600) (lf 286725)) (node (lf 105563922071696) (lf 963875882433953856) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033746499) (lf 8043555127638289121320) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 963875879145504832) (lf 14832853205) (lf 14832853205))) (node (node (lf 79174032212100) (lf 3211591) (lf 7969903243938975268876) (lf 79174032212100)) (node (lf 26940786663433) (lf 1144037459715145824) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504007331) (lf 126451891093576) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 3416479) (lf 8560226081394077073430) (lf 14026940553)) (node (lf 16040583343) (lf 963869282075574296) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7527091336166825705524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16108036326) (lf 139646433427556) (lf 16108036326) (lf 16108036326))) (node (node (lf 5972959257) (lf 1035920282600914984) (lf 972888576092618800) (lf 5972959257)) (node (lf 3557105689) (lf 123152013983768) (lf 3557105689) (lf 3557105689)) (node (lf 122610110881943) (lf 98964100382772) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 1103496271203270726) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335431) (lf 3440925) (lf 8560262102494514708488) (lf 1335431)) (node (lf 12013854883) (lf 112155286896647) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 819747497869492264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701911) (lf 8486466149786613104704) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 7010483405318030360596) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 139647037456504) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698504387) (lf 8264961094718503436332) (lf 14698504387) (lf 14698504387)) (node (lf 61029808136231) (lf 1035940072535146572) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7748434236364146507923) (lf 98965375057944) (lf 8560226083593100328986) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 100063611633688) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653840) (lf 7822284277342989189172) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 925773) (lf 1103490769752735756) (lf 925773) (lf 925773))) (node (node (lf 981886983751221386) (lf 819754091852234759) (lf 8560289153779092930622) (lf 981886983751221386)) (node (lf 105015911276699) (lf 756690507358601244) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 8486367065097252634678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 5682263782215928414216) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8191020978444014092300) (lf 4630618117)) (node (lf 99517145063557) (lf 139647305891912) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 963862685005971496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579599) (lf 1008918473160097864) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 385041) (lf 3440993) (lf 8191246162823429537812) (lf 385041)) (node (lf 12550758563) (lf 819747494782369816) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 918828887084433452) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407143297191) (lf 981902374564741206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087519248530) (lf 123154362794008) (lf 747687701318516772) (lf 954862087519248530)) (node (lf 1499191) (lf 112155286896664) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 98964100153396) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 1103473178908606496) (lf 16175194287) (lf 16175194287))) (node (node (lf 121506840682645) (lf 1035926879670681652) (lf 8781623070961850581072) (lf 121506840682645)) (node (lf 96114251527134608856825886) (lf 8855256896282189807644) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 48933972287513) (lf 918834387595395126) (lf 48933972287513) (lf 48933972287513)) (node (lf 1999068) (lf 8559964864919107715080) (lf 1999068) (lf 1999068)))) (node (node (node (lf 581639) (lf 3309881) (lf 6272613637970259607564) (lf 581639)) (node (lf 127004935774371) (lf 1008923973604081750) (lf 127004935774371) (lf 127004935774371)) (node (lf 57729259987013) (lf 8486466136592473571368) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025179345) (lf 117655797940296) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695919) (lf 3342703) (lf 882787994900496406) (lf 1695919)) (node (lf 1433647) (lf 918828887084204056) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 954857685714108460) (lf 14027448523) (lf 14027448523)) (node (lf 66527500755017) (lf 119854821310554) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 963870385950048390) (lf 954848892238331932) (lf 8191246172719034187814) (lf 963870385950048390)) (node (lf 1107986125593821334) (lf 963886874261880856) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9002984002601856041108) (lf 8043744285419708792884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 1103490771497566246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596055) (lf 100064618807350) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287656622) (lf 963856090218020892) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1558297154224275482) (lf 1144014369366933558) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 747672308155727880) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 7969876220142187741192) (lf 548875)) (node (lf 123158188531856) (lf 105559827677195) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235326147) (lf 6715425583125804515368) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 1080969471201968192) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3342663) (lf 5903633724897170210836) (lf 1138699)) (node (lf 57727112241161) (lf 131950724382820) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175202411205714526218) (lf 8264952087519248678956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731139264549) (lf 954875277900152908) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1543675923) (lf 3441023) (lf 6272613645666841002010) (lf 1543675923)) (node (lf 91882494649641645491191848) (lf 1035926877187244056) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085573325) (lf 819754094939258932) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957033582760) (lf 1103463281693196296) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 50031738740763) (lf 1144006672784883723) (lf 1044953867785797680) (lf 50031738740763)) (node (lf 8120705065) (lf 126450683117592) (lf 8120705065) (lf 8120705065)) (node (lf 122609976631495) (lf 1080962874669400116) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 1103509466550960216) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 3244321) (lf 5682263784414951669772) (lf 1597579)) (node (lf 8338730055520019054755) (lf 119855827861576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 7084387486198430908456) (lf 116561924366530) (lf 116561924366530)) (node (lf 105785658228184424664121374) (lf 1008911876358930496) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112710479126669) (lf 3359063) (lf 7969741118750436147220) (lf 112710479126669)) (node (lf 127554691580068) (lf 819740897712504856) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388921869) (lf 7084387488397454164012) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608643271) (lf 8043744303011894837332) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 102263909990424) (lf 7969741125347505913888) (lf 46732801155093)) (node (lf 12550824099) (lf 102262634922008) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8486367063997741006900) (lf 6107619411) (lf 6107619411)) (node (lf 630829) (lf 1103472078591655956) (lf 630829) (lf 630829))) (node (node (lf 15944730714125) (lf 864790093830291508) (lf 7969930296323065118788) (lf 15944730714125)) (node (lf 104466155389082) (lf 774704904525938716) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882133) (lf 918834384642572342) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 7305577260705321746440) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 7453160222693544607756) (lf 11074084997)) (node (lf 810740302977712260) (lf 1080976070084001868) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821735768159698950) (lf 1080956277062434856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144037465621446862) (lf 112158239719496) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 385055) (lf 3375461) (lf 8781587009179482718228) (lf 385055)) (node (lf 26941055131661) (lf 954855485616750616) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 1008900880974020652) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8781695141208057757862) (lf 1035945568885309526) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1237015) (lf 9328951320) (lf 972867685371478052) (lf 1237015)) (node (lf 30239992635415) (lf 123151745351704) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 8265060178308352278580) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203907735759) (lf 1103492970118201376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 990879889489084564) (lf 837769595577647158) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691405487) (lf 864776898415689756) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769369) (lf 954863184614424630) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 7969687068957837836296) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1630343) (lf 3506491) (lf 7969714092754625363980) (lf 1630343)) (node (lf 127005875298467) (lf 1144031962157006934) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 1008898683561574440) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890961569) (lf 1080983764853276744) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473613) (lf 3424627) (lf 8191210135125922136086) (lf 3288473613)) (node (lf 7449485359) (lf 1008900880973791256) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 963864886311043116) (lf 13893198023) (lf 13893198023)) (node (lf 62129454227529) (lf 1144034160576233562) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143619768329) (lf 810740300963545128) (lf 8560262118987189125158) (lf 18143619768329)) (node (lf 3691421737) (lf 1080980466318344216) (lf 3691421737) (lf 3691421737)) (node (lf 52232775721031) (lf 963869284357554228) (lf 52232775721031) (lf 52232775721031)) (node (lf 7583965233) (lf 134703730999344) (lf 7583965233) (lf 7583965233))) (node (node (lf 53328528777241) (lf 864793392365174842) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592289) (lf 85769960849436) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350219) (lf 918836583665827898) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 8191102041038283653128) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7969885227341442498568) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1035933476740448320) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 7822230227550390878248) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 918839883811356736) (lf 14832738461) (lf 14832738461))) (node (node (lf 614411) (lf 3342667) (lf 8191029990041315360788) (lf 614411)) (node (lf 2751766537) (lf 1080990363735162982) (lf 2751766537) (lf 2751766537)) (node (lf 120410416455883) (lf 9371756731943835041836) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778560549) (lf 981896875664425036) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403094675) (lf 126452897726475) (lf 7969714100451206758426) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 837769590141796376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085556881) (lf 9371765743541136310324) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040681643) (lf 1103486371437723656) (lf 16040681643) (lf 16040681643))) (node (node (lf 102814874558611) (lf 864785695783780396) (lf 7674728344649111994430) (lf 102814874558611)) (node (lf 11511308769138040963096) (lf 126451891093528) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 122609976533143) (lf 837769592960401462) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 6272559594774731063308) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 9060515912) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 8265006128515753967656) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025195727) (lf 105561170149440) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112711552966797) (lf 3440987) (lf 1071938082557001748) (lf 112711552966797)) (node (lf 1400875) (lf 963856087935844376) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9371783753541599313964) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 1008922872817385556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108525670547) (lf 9328721944) (lf 7969876233336327274528) (lf 117108525670547)) (node (lf 3557187605) (lf 954868679756480536) (lf 3557187605) (lf 3557187605)) (node (lf 14295916691) (lf 918833285130944564) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541540398) (lf 1103489670777962516) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1279039888305635340) (lf 954862086377865268) (lf 7969930297422576746566) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 810733699665920028) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348761) (lf 1008906378532159542) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 6272568599774962565128) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 5903651734897633214476) (lf 13221601413)) (node (lf 56627600613411) (lf 1008922873824018516) (lf 56627600613411) (lf 56627600613411)) (node (lf 127008023109831) (lf 8265060171711282511912) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690018337) (lf 116554944118856) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187979) (lf 3228009) (lf 7969714098252183502870) (lf 1187979)) (node (lf 26941055082509) (lf 1080956277062172696) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 94566053642284) (lf 6376005711) (lf 6376005711)) (node (lf 1908841) (lf 1035945570093285462) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 9060679704) (lf 972868784883105830) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 8053653528) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785941) (lf 9371864822732938641460) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040911023) (lf 134701180649508) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846491) (lf 100064618414134) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 85769960620060) (lf 140200686117039) (lf 140200686117039)) (node (lf 123159866687700) (lf 8855446061760190873654) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310388927) (lf 7674566185375712411656) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 7969759128750899150860) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 119855828107354) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852101) (lf 8855473075661373751336) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976714764448) (lf 1080987063388209224) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5435957257) (lf 3408249) (lf 7674728322658879438870) (lf 5435957257)) (node (lf 4228243495) (lf 94566053412888) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1080958476085919788) (lf 16040714439) (lf 16040714439)) (node (lf 57731139051561) (lf 1144037459110953056) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48929945346057) (lf 92368037019688) (lf 8560262121186212380714) (lf 48929945346057)) (node (lf 4362526745) (lf 1008923970718318616) (lf 4362526745) (lf 4362526745)) (node (lf 52232641372183) (lf 981883682867068980) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175186128) (lf 1103492972131467326) (lf 16175186128) (lf 16175186128))) (node (node (lf 87045020344130017658339344) (lf 1008908580441292858) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953567392) (lf 1144000075715772444) (lf 12953567392) (lf 12953567392)) (node (lf 122610245066907) (lf 918836585276473402) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 882780298319101960) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 7969903241739952013320) (lf 1335429)) (node (lf 11476967587) (lf 105562176946240) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 9371756729744811786280) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034767) (lf 954868682172563520) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1663115) (lf 3293521) (lf 7231817312605183361044) (lf 1663115)) (node (lf 7046832169) (lf 1144040758250029158) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 7527091331768779194412) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616135) (lf 1008918474770874444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013723795) (lf 92368305192984) (lf 8560172040397571784730) (lf 12013723795)) (node (lf 3959873587) (lf 954863182198259736) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 8855274923874838855732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 15973564586) (lf 1103496267042521096) (lf 15973564586) (lf 15973564586))) (node (node (lf 837755303000948874) (lf 94567328940076) (lf 7969885257028256448574) (lf 837755303000948874)) (node (lf 1414164371814629402) (lf 6346436651858344083484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8191327264458147414166) (lf 7822284278442500816950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 7453115184498247565320) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 7305577262904345001996) (lf 2483101701)) (node (lf 99517145063587) (lf 131950724382792) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 864783495485456424) (lf 56630151028807) (lf 56630151028807)) (node (lf 140202833862863) (lf 1144019866925072448) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 7969876226739257507860) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 85769960259608) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 8486367059599694495788) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526567) (lf 1035944470581657684) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136348821) (lf 117656804573208) (lf 8191327234213792120864) (lf 117110136348821)) (node (lf 134152566751396) (lf 1035933474257109016) (lf 134152566751396) (lf 134152566751396)) (node (lf 14698569923) (lf 1008905279020531764) (lf 14698569923) (lf 14698569923)) (node (lf 13503584176538181550126) (lf 1103500665894404116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 121506840682651) (lf 98965107015732) (lf 8560289158177139441734) (lf 121506840682651)) (node (lf 69823216705591) (lf 810733702887145500) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287332425) (lf 1144014369366540342) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 7305586267904576503816) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231817308207136849932) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 116557293224020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 954855486690852904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1585320401457315872) (lf 981902372551442504) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433739) (lf 3244399) (lf 7969741119849947774998) (lf 1433739)) (node (lf 11611226276) (lf 819749693805658136) (lf 11611226276) (lf 11611226276)) (node (lf 7449731147) (lf 918828888695078956) (lf 7449731147) (lf 7449731147)) (node (lf 57731273498665) (lf 1144031961552978006) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517546408279781031942) (lf 810733703893778460) (lf 7674728331454972461094) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 112156897542168) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 954862083760619572) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762097385646) (lf 1103512761596231716) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080595991) (lf 1008906381149601846) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 954848889621086236) (lf 140200551833775) (lf 140200551833775)) (node (lf 15034163412) (lf 1144014369366769718) (lf 15034163412) (lf 15034163412)) (node (lf 140204243271870) (lf 6125057697579801018376) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 1044912086343614476) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 123154631262304) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 6715425585324827770924) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859683) (lf 131948912345160) (lf 1859683) (lf 1859683))) (node (node (lf 9731940489) (lf 3506553) (lf 7969885235038023893014) (lf 9731940489)) (node (lf 12819226795) (lf 864790088797028376) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1080958476622889004) (lf 53331750395977) (lf 53331750395977)) (node (lf 66527500509225) (lf 1080990361923141732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677893641) (lf 981877086803935272) (lf 972885277557686320) (lf 1677893641)) (node (lf 8120623129) (lf 1008926169741606936) (lf 8120623129) (lf 8120623129)) (node (lf 103367511405016791359471638) (lf 1008905280631341108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 1103500669115629636) (lf 974899) (lf 974899))) (node (node (lf 106113677893777) (lf 105562176553024) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581216) (lf 7084324435803647606824) (lf 1581216) (lf 1581216)) (node (lf 999920078253801626) (lf 1035930176930496570) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 7231979435594699227144) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 7305793433487435923464) (lf 548869)) (node (lf 123156108116112) (lf 981890280943468608) (lf 123156108116112) (lf 123156108116112)) (node (lf 13356277955) (lf 8264916056523206393896) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 1008911876090298432) (lf 14832853197) (lf 14832853197))) (node (node (lf 756683911430455428) (lf 3227975) (lf 8191327223218675843084) (lf 756683911430455428)) (node (lf 57727649128487) (lf 126452897726564) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 7822230229749414133804) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859779) (lf 131949449314376) (lf 1859779) (lf 1859779))) (node (node (lf 14027071633) (lf 3359103) (lf 8191327228716233981974) (lf 14027071633)) (node (lf 1071961176664260774) (lf 981883680853491736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553901283135817486237712) (lf 7822239241346715402292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131957033582760) (lf 1080990362460094566) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5972893705) (lf 1080956277062172679) (lf 972891874627551280) (lf 5972893705)) (node (lf 8120606761) (lf 1080987063388209176) (lf 8120606761) (lf 8120606761)) (node (lf 135804250415303) (lf 1144013269855141940) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597575) (lf 3490077) (lf 8781623031379431981064) (lf 1597575)) (node (lf 15235080355) (lf 112159246352456) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 8855256902879259574312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690001951) (lf 963875881427320896) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95117487743109) (lf 3473749) (lf 7231844334202947633172) (lf 95117487743109)) (node (lf 128104447402121) (lf 756690501989793816) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043708269824413548682) (lf 8855256905078282829868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563847118798886) (lf 1080976068808933452) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 100064618266648) (lf 8191327230915257237530) (lf 1220629)) (node (lf 12550856883) (lf 1144014369366392856) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 925741) (lf 1103492968776024076) (lf 925741) (lf 925741))) (node (node (lf 1286173) (lf 819754097288069172) (lf 7674737355146901635140) (lf 1286173)) (node (lf 105015911211163) (lf 6641602571436743295004) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 8855301946572114755638) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 5903624711100845686792) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 8559955859918876213260) (lf 4630814725)) (node (lf 99517413499013) (lf 112159514984524) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1008898681950765096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1008928926708973774) (lf 112156897542216) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 647185) (lf 3490145) (lf 7674755343157132083220) (lf 647185)) (node (lf 6862972516324592599178) (lf 864783491727163416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 954857684640268332) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135805189808295) (lf 9371927891819419615318) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 954862087049461892) (lf 123151744958475) (lf 8560036937906308562980) (lf 954862087049461892)) (node (lf 4228309031) (lf 116553870278680) (lf 4228309031) (lf 4228309031)) (node (lf 48933972254741) (lf 1144013269854912564) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 134700912214048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506840682637) (lf 98965107179572) (lf 8560289168072744091736) (lf 121506840682637)) (node (lf 96114251527134608588390430) (lf 819740902141902876) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426865689) (lf 9371864823832450269238) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 5903651732698609958920) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122439) (lf 3359035) (lf 7010483400919983849484) (lf 1122439)) (node (lf 100617059377319) (lf 1035945568885194763) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 963862687287787560) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179297) (lf 1144031961552699464) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 927837190414745734) (lf 3482023) (lf 972859988790083606) (lf 927837190414745734)) (node (lf 3288719403) (lf 954857684640038936) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 954857687056285740) (lf 14027448519) (lf 14027448519)) (node (lf 66527500754985) (lf 1144034160576069722) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117659959222406) (lf 1035913683047514123) (lf 7969930279830390702118) (lf 117659959222406)) (node (lf 1107989974220062870) (lf 981901273039798296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002017000365523092) (lf 8265105214304626065460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 1103492970520854566) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375858207) (lf 100064887242806) (lf 6375858207) (lf 6375858207)) (node (lf 1144019321196298414) (lf 981870487385358364) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1558297154224209946) (lf 864793387868880954) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 7231871349203642138632) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 8191237149027105013768) (lf 286739)) (node (lf 1335331) (lf 105562445217856) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7084360464600666636328) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 105561169920064) (lf 15101304989) (lf 15101304989))) (node (node (lf 106507) (lf 3162443) (lf 6272568606372032331796) (lf 106507)) (node (lf 3288670245) (lf 9060679780) (lf 3288670245) (lf 3288670245)) (node (lf 12175256455500821782538) (lf 810742497637990444) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 6778806341) (lf 954875279242330188) (lf 6778806341) (lf 6778806341))) (node (node (lf 1812127763) (lf 3506559) (lf 7010483408616565243930) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1080962874132037656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 8486322028001467220020) (lf 132505178595533) (lf 132505178595533)) (node (lf 16108036264) (lf 1103469878763061256) (lf 16108036264) (lf 16108036264))) (node (node (lf 85231410240267290920763402) (lf 810742500255236140) (lf 1071975465952673840) (lf 85231410240267290920763402)) (node (lf 8120705049) (lf 131948912345112) (lf 8120705049) (lf 8120705049)) (node (lf 122609976631447) (lf 1144013269855305780) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 3277089) (lf 5903624713299868942348) (lf 1335443)) (node (lf 1351717) (lf 119856096297032) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 837761897721184296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 105785658228184424395685918) (lf 1008911877701107776) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 112711552868493) (lf 3490135) (lf 7969759133148945661972) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 864776894657298456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5167996997) (lf 837764093523214380) (lf 5167996997) (lf 5167996997)) (node (lf 128108608643239) (lf 8265105231896812109908) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46731190509573) (lf 105562176487448) (lf 972865486348222496) (lf 46731190509573)) (node (lf 12550824083) (lf 1144016568389681176) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 8855301945472603127860) (lf 14430150867) (lf 14430150867)) (node (lf 1639371843725525036) (lf 1103473178103300116) (lf 1639371843725525036) (lf 1639371843725525036))) (node (node (lf 18143888187405) (lf 98965106786356) (lf 8560226106682844512324) (lf 18143888187405)) (node (lf 102816283967642) (lf 774704905868115996) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603545) (lf 954863182198407222) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 7674512142180183867400) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 7674521151578461880332) (lf 13221568645)) (node (lf 810742502000967812) (lf 112159246712908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211393151171) (lf 92367030386728) (lf 118211393151171) (lf 118211393151171)) (node (lf 1144036915530088654) (lf 1144026463994478664) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 647199) (lf 3391845) (lf 8191327227616722354196) (lf 647199)) (node (lf 3288703019) (lf 963862685005709336) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 94564711465004) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 1080981565830103126) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 30238650343447) (lf 126450682494987) (lf 1044925280483147812) (lf 30238650343447)) (node (lf 34638307581975) (lf 6711476248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 918833286741590068) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203907735727) (lf 1103496268653133856) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990879889489084556) (lf 864791193073483830) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200686117051) (lf 981870486714122268) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526426767385) (lf 8855401025763917086774) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563509310) (lf 7010483398720960593928) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1122313) (lf 3522875) (lf 7969732107153134878732) (lf 1122313)) (node (lf 6715398561535624495238) (lf 1144031961552699403) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745223) (lf 1035920280117870632) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890896033) (lf 119854821228616) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957261) (lf 3506547) (lf 8781505945485701529622) (lf 5435957261)) (node (lf 3154468903) (lf 94564711235608) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 981879283478380588) (lf 14966972619) (lf 14966972619)) (node (lf 62129454227497) (lf 1035951066443448416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214797335) (lf 819747500218302504) (lf 972870983906361386) (lf 2214797335)) (node (lf 3691421721) (lf 116556286296088) (lf 3691421721) (lf 3691421721)) (node (lf 52232775720983) (lf 9371909858729212428340) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 134706147213360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 53328528777233) (lf 102263910105146) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356162593) (lf 1144000075715608604) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350171) (lf 102261292859450) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 8560036922513145774088) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 8191246156226359771144) (lf 1106053)) (node (lf 3422871587) (lf 1080969471201902599) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 810740298614734888) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 918839885153534016) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1155211) (lf 3178833) (lf 6272586620770541846548) (lf 1155211)) (node (lf 7046766629) (lf 126452897874022) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 6863008545114027376684) (lf 13893214411) (lf 13893214411)) (node (lf 13134550210374361710628) (lf 981896877006602316) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12013707411) (lf 85770966892568) (lf 882790193923751962) (lf 12013707411)) (node (lf 1466419) (lf 864791188308672536) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 7084387492795500675124) (lf 132505178579089) (lf 132505178579089)) (node (lf 15235375275) (lf 1103489669972656136) (lf 15235375275) (lf 15235375275))) (node (node (lf 120407060603027) (lf 94567328710700) (lf 7969876249829001691198) (lf 120407060603027)) (node (lf 1531963) (lf 1144040757645852696) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 8855274924974350483510) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1089541) (lf 3211559) (lf 666609713886167052) (lf 1089541)) (node (lf 55528894341157) (lf 9328951368) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366468) (lf 864783494143279144) (lf 116561924366468) (lf 116561924366468)) (node (lf 140202833862875) (lf 1144019866924908608) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 7305793440084505690132) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 981870486713761816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 864785691287486508) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805324288199) (lf 9371954912317672259668) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 117110136283283) (lf 112159514787864) (lf 8560172043696106668064) (lf 117110136283283)) (node (lf 3557072917) (lf 963875879145439256) (lf 3557072917) (lf 3557072917)) (node (lf 14698602707) (lf 954862082686779444) (lf 14698602707) (lf 14698602707)) (node (lf 13503521126143398363182) (lf 1103490770289606676) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1279038238836817932) (lf 963869285364187188) (lf 8560226107782356140102) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 8043591149838238384156) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882121) (lf 100062269603894) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 675614714117668872) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 56628540153895) (lf 1008922874092453972) (lf 56628540153895) (lf 56628540153895)) (node (lf 963883583311200390) (lf 918826689671823400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 53332689952801) (lf 1080980466318344264) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 3309929) (lf 8191075027137100775446) (lf 1187975)) (node (lf 3288703013) (lf 92367030124568) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 7822338316140471222316) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243941) (lf 9371981935014948159574) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517438318590189256710) (lf 9329115160) (lf 1044926379994775590) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 139646433034264) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7896161325630509187124) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718415) (lf 1103490771363348516) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214846487) (lf 100060390408203) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 918820092602056732) (lf 105015911309487) (lf 105015911309487)) (node (lf 123159866687700) (lf 1008906380142968886) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310257855) (lf 7969714090555602108424) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 79790579942186610048679940) (lf 3309887) (lf 8560054939110678544396) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 1144034160575987719) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1035920281325846568) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976714698912) (lf 123153356161096) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288604689) (lf 3424633) (lf 7969876227838769135638) (lf 3288604689)) (node (lf 7449468967) (lf 1144008871808172056) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 94566053871660) (lf 16040845519) (lf 16040845519)) (node (lf 66528037642313) (lf 1035951067651424352) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972893719) (lf 92368305455144) (lf 972881979022753840) (lf 5972893719)) (node (lf 8120705079) (lf 117654455762968) (lf 8120705079) (lf 8120705079)) (node (lf 65426780905495) (lf 9371927873127721943092) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124957392) (lf 1103490773510832196) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 87046200935750735069642768) (lf 1035930175722176523) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581246) (lf 6641602578033813061672) (lf 1581246) (lf 1581246)) (node (lf 122610245001371) (lf 8855355991966666555450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 936823494652854280) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 7969930263337716285448) (lf 1597573)) (node (lf 12013838499) (lf 105562445381696) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 7084369471799921393704) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825498701915) (lf 8043744292016778559552) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1155085) (lf 3342673) (lf 7305604288900155785236) (lf 1155085)) (node (lf 57727649128457) (lf 1144040757645852683) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439491) (lf 7822239236948668891180) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029942616103) (lf 1080976068271964236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161207443) (lf 94567060045848) (lf 7969885237237047148570) (lf 14161207443)) (node (lf 12282405043) (lf 100062269456408) (lf 12282405043) (lf 12282405043)) (node (lf 1080978823360118928) (lf 837768494790950964) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15168258218) (lf 1103512759717183496) (lf 15168258218) (lf 15168258218))) (node (node (lf 981870491076804746) (lf 1035922479140667403) (lf 7969930293024530235454) (lf 981870491076804746)) (node (lf 1414164371814563866) (lf 6715371533333206204444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061571222) (lf 7896071254737473241142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7453151215494289850380) (lf 4630585349)) (node (lf 99517413499043) (lf 9060679752) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 9371810772940340330536) (lf 56630687899719) (lf 56630687899719)) (node (lf 122610245099727) (lf 954875276826345544) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8560172037099036901396) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 1144000075715018776) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 8855301941074556616748) (lf 121510062301381) (lf 121510062301381)) (node (lf 127008828350631) (lf 1080980466855444564) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283269) (lf 119855827861528) (lf 8560262115688654241824) (lf 117110136283269)) (node (lf 134152566751380) (lf 1080969471201902616) (lf 134152566751380) (lf 134152566751380)) (node (lf 14698569875) (lf 98962757976116) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 1103509461987557396) (lf 16175194343) (lf 16175194343))) (node (node (lf 86322065875085) (lf 98965375451188) (lf 8191327257303536304202) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 9371756723147742019612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 7822338321638029361206) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 7674521149379438624776) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 73735) (lf 3178809) (lf 7305604284502109274124) (lf 73735)) (node (lf 88859811120685952419553286) (lf 116557561659476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 954855488033030184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738332016672) (lf 1008923970718318664) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695883) (lf 3260783) (lf 8191102048734865047574) (lf 1695883)) (node (lf 11611226252) (lf 837764092583575576) (lf 11611226252) (lf 11611226252)) (node (lf 6375989319) (lf 8855355984270085161004) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642343) (lf 1008926170010091610) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118209782145171) (lf 810733704162213916) (lf 7969876236634862157862) (lf 118209782145171)) (node (lf 855784546461073558) (lf 1080976068271767576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 8855392017465150701620) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 134701314867238) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 100064618643510) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327662) (lf 8855392004271011168284) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1794139) (lf 8855473083357955145782) (lf 1794139) (lf 1794139)) (node (lf 140204243140798) (lf 6272631650169745866760) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 79791760605869320014209030) (lf 3195205) (lf 7969849200743446724620) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 1035951066443415563) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 6862999537914772619308) (lf 57729259970569) (lf 57729259970569)) (node (lf 6913040483) (lf 8053882952) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715085) (lf 3539321) (lf 8191246163922941165590) (lf 10805715085)) (node (lf 16040452267) (lf 98960878764056) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 6863008549512073887796) (lf 62127843418185) (lf 62127843418185)) (node (lf 108807456308923179341512744) (lf 126451891093604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972893717) (lf 1008898684568207400) (lf 999906875724562480) (lf 5972893717)) (node (lf 4362510377) (lf 119853479051288) (lf 4362510377) (lf 4362510377)) (node (lf 119311441748167) (lf 9371954894725486215220) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 1103509465208782916) (lf 811091) (lf 811091))) (node (node (lf 123705863938193) (lf 105557948629003) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 774711499716657192) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 1080966173204283450) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 7305766411889671651336) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p41180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a9b6c10105c54dae40287f500f5202e40580d2a6d31f241e4536780be05b40ab52098cae48229b2c29f08e61fa602f87e8a68305b49a053639002034a9b0c0d3100224049afc84b07e20c4a9aec25104b94d6e0b9883c91d724144758782a6b3017c13f803d00ed4d5e1cc83bea6ab1fd442752a3a54601fa9a9c16d01e20a14174883ca6a30fbc18952b78cae142a41ec05f25d222fc41e825b001e001495b52e980be1fe440a92e8a5af4b5c12f534f8f920f1a43ac8e110e94aee06992bb03f54d3696e881a908f22fc423534b80d216140b1488191e222029a4c24d043a0b7a446c8791119200e40180d2a413034c285920910014d1e98781f4856f0e6415b53458a5a186c2f2534381260ada434c90510d14d0602f80f103ae07d40aa933fa5ba20b299ec6b908b91fae3f5889ea67707a41fc533987660fe295cc06925711fbe3f788a8a66f149432e53358bca4cce48588b3920a22ca47bc8f911ed202640480d2a663241418d886907394cbe45788c9121d228e48288a2a65b0c6c1ce4841908248e4185532b84ce0d82994c20107f54c9e2898774a64b1eac31287cea6470ecc1fb5321a5420ff298fc31d077a0e72950c0ff25414c76437887d11721792483c909120e4a1298dc4eb01cd4c6627b864aa62f012c044483581fa20d295fc0d3257e210a98ac9011081491e0269246a62719942d0531191e220e2987c82d0feb23c43fa530d82da07d2985c06101a64b640ae530990960c4a983c0fb01a5219e4848866a60b041c338820ca607210c972830e8fff240c3ff52b1a54a0c3a466c78325622332979c09300c6085497982b9106e4c064818842a5af4b5c41c52ff84020ff297ec06325e54b4607682d5061d20d604b8049016d1fb644687eb81a61fb440547e5906a20f43f287eb0fe2222c96852fb900a034a3f4c0d3100220143f287e90fe2221c968d2d100f54be64788886a5ef20f445f888aa5eb13bc32752f3842a0972978c4050aea1132977c17325994bb60259214a5d70184079829b02e6034c40088050fca1fa43f8881125d301dc0018154810f013404352d3a5a6034a051c0a306164b9e3ff92e592062132971c09d25c3139407352dfa5b2034a96ad2d501a54b764788810a5b703dc1f892a6a5b3204496bc8f110094b56403922f02a94b4e404831110a71fac42952d1800e111a950c09703864a82967c85f101b240440652cd80ee4a8e06992a30fe12076470881ca5674acc41a52cb83ba0552964c3f106154b1e48088348107019c041481992062062962c0ff07f94b0e4808882a583034c40c92bf9206200a95ec7e5105607da957d2af10114aee951882a834302640d052b982260582409c81311c220ea95bc15500ee4ad640692b392021fc2958c90911d14abe12d92ad8fd620f2955c30106c9094641e80d30fd62022124c249003a09420d2c09903494aa610a825a834b046c0d252a786164a96069884b2547240440052a180a202da94fc0d907cd4a760358301043609ba044c06701114a6e0358301043609c294cc0d907fa0f8a94bc7a10f9a477e8ef87c0a3f7013c8fd529581320692949c7470fb94a462e485030dee4952947c225044e1e6292ec61524b91fbe3f788fca51b1e6c3e2528b83da1972944c7a30dca1f02943c18b03654a163d087ce90b3241442c527f8f3a49fa941c10704154a063d7843f0af149fe18f833ea4fb49cc32e527b843e00d293cc8a50a9549de029824aa4eb1eb43e752739146241446152718a56152a937c6070f8923b64768782a4db145c3ba526b904a229647c88a4a4d304843cc5267820e0ff2932c8b7119221b2458c9091161498e458890911e549862bc88a1115b2424456525f8c2a02b40ff81cea4bb07f405681cea4b71e1c8f5525985fa0b1a92bc607093a131292ac7c124a7196c292c8f711f2231228dc51b01b61492928c5ab249f14a42a4524d803600c4217524b8b2a163409252498c16081a923c06705520222922c60d040d490e19d81170281481e2079206867b1e7419e52418d5a1e6291fd23f203e11ac80a523fa46a40842379012a47b0c3c91dc835247324044254871920221c291bc0db040d48d62408469203148ce03684590f6e115a918c889245f2384409522d88b248ae35686b70f3148a6190833ca44f037c0718034843f087c11087988b3b1edc2ce806d09da1162912c06d09da115a042c067020e0212911c1030409488627b80e6a43f04642a0521d8c1a132290dc78d0f26167a862c4e90c8d425686790950ae2431290cc4d10a11485e0818206a42b040c909c067010922ee48088baa423044c0a1520f8c1a1332906c669241713a4291408780ce0aa404352099202225a903c09d09da129a2d1c5a30f1e1672902c66f0f89480e33187c4a403167c2ce87b723fd47c604e840923e147fe27391fd80da101c22c51fb80ce041404351f98cd247de274864aa3eb019c2738458a3e7019c0828084a3e312dc27284a6a3df139c22b51ed8f1247ae30a87c4a3d3088c16351e791ea233e48288cea3cb1e248f1c60d0f89478636291d4a3bf23cc8eec909120d476e091819ea3b314cc29a8034a3af0c741da839aa3ab088c17d8276a3a7186c29685e29c4338842d985b71c0d388670285c91c4147462d985b71b69473e1bb838d184d473627f85031d39) (ReplayFast.packedGroup 6 0x9e40415439868e4e2aa1bc06901cd50d6334820aa8670e640ef818ea863050c0a58117067950be3ae942d8d021c7aa15c401088950a63a180e6a84f236441f542582260592a11c05b085d4eb603493aca8431a6422c541f82c600c422b541d809a020aa0dd38d0865506600d9212a82f00e40d59346a6a3214c9a8541584ba004c22353ff89ee4ffa987c4f3261d504e2038456a8230d6c1a98798a81f0ba434f940d8ece1cda910c3052441500e2799402a8171a04367540986964b2ca03c81304bd50161e880e6a807165422e530f880e4fda0fbd30f03ed50062798456a7a34f449c553ff8fb24f9a9fec31b07354fee3af8708a7f318442b153f78b2a115a9fac4e70a39072608081c9098602e29f9c4070b06115a9f8c03308614fae464880b0fe222349f553ef890601fa9f6c21f04954fae03d8007088948f6174869f0ece48f412e53e98aea05729b9c8c926e54f9e182875ca7cb04cc11e8034a7c715ac32353e1880e117a9efc25b05760d141cb83dea7bb157421953db8ad64f6634c845ea7af1fd403d535da6ba21129eac401088d4f4e3d987daa7a320ec4318392a79f0c149e6c4f501cd4c0e173930305714f2e3ec830507c94f26017811d067e093a9e3d38b10264b2a9e2c30501cd4f0e40692caa7830e5c1f483dea77f1fd403f53bd880e10ca9ddc4d31191210604982cb042621029dcc17d00ed4ede0269214a74f0e24490538f820e081a9c6c40d08161e629bfc077256a4b2a9bcc7b30c761f6a9bbc4c30f894d9e463865aa6cb041c28e5363809a484a9aed31127154d4e0b692caa6a30c4c393830a86cf058c3dd836086bf0d7c3c88366a5e74bdc22352f18f7e0e52402c06b100921061738840a5af007c9d340a3811e028a95bc06326b9492603192d6a45b01b491652458096484a91fc09526c948d626c938e92130ba49bc47e580ca1f922cec59d0b3d0ade04982b6920b135495b490385d64d42480c095271923e617a937e91e3136c97848ef8daa48fa476c615248923a6309924891cf075c9b348e583ae4d4a471c4d326ed238617792f291b7120c91a407b80be01ea03bc05f00ed01f602f807c80f3017c03c407f80be01fa0c7c091031d096e031825a814b023c05242b981260ae20c8c0910321064e048819288930194224444780ca111a246c095091911160328444889b0194226444b80ca112a130c06304c10976031825c84bf018c12f415d80c205720abc06102ad0566030815882b701840ad415580c20552245c0950915123e04a848e8923025424842bb81260aea249c0950925235647c88ec9047241441148d391e22352430c8f110c120ce4788832919324049b1488f9202236a43ec901111d21ee43e887a90df21f4437485d90fa2172414c87d1051231e46488c6916f232445b48af919222ba454c8c91151209e464882691a3239c469487991ce23423f3c9090fcd1cbe43c872e91b321e4472489f90f2227a45fc8bf11c5235e45f88d690cb22fc43248bd91c222f2431c8e110c520be470882e802b240c00a487f920621fa3c1c8ef0f051f9e47487828e5f236439740158fce00529a3c0f100be4d1a9dac39903be0bc41df538b80c64e2a965c10f00c24b2a99ec4e72679496604d9258a487015c92151ef80da47ba906c1072419129e04e84a6817f025c05f40bb812e02ea1a0c79d0681478603591e084df01ac137427780d609da139c06b04e509c6035827084eb01ac13a42c781360b1a8f4c09b23d1158e3cd856288b301b422c416780d2059a045c067011502e604b80b8816f025c05b40bd812e02f20b2c06902c9058e03481628ad31e6c2b445658f3615922b0c79b0ac1159e3cd8566867f1e7419f43438f3a0d0a8edc09923b5067e04c819e833b02640ce41a38132068a22dc06d08b51176036845c88af01b422b52298f3a48a2912c40f24494ece0828086a763013c90a51d580d647529d7c04901fa484a9d6c3052635210642082b8a68f4d1c03b53ab8d0e00d29d4c1c70f8905860348160a5cb0bac07b83ef061520e61a3883890874b9442150c58cd243129d3c033049d4e96011803108b14e8e3388522a743199c103539f8cce082222fc06d08bd4aa614292a8a73b192c326935b8a6e17fa9abc7410fc121de45f8876a55303cc9ad483985ea018c0ef935710724aa2983c1dd257b0d2c41e4839907223c44394ce98c4a33a244ac8791129200607b8095260e196495e8800a737086c12552bfa57e0aea9c3c04f23e5201e031938681a7201c069530789a24c1a9cac4e701cd204627480e6900b017c069805f1002201448088f10fe2204403b939502a94e663b48506a72f199c2d0539584f20d14137539381264c2a9c8d2c30fe14e3e02f80950fda4dd29bcc05f26f14cf6035933ca67f4cfc0fd538d880a124a96bd2d701a54e2e17792a89dd73bac21f8e70a7132214448c90311214e1e1a38260a5b3017c069880112021fc403d800526b948e606992d902ad221e0698801100a240447887f1110e01e40038444910748e4441538586ae0f9a9c1c5d1085d4dfe0ef809126fd4e061a7883ca6ff043c9bec34f26154dee328862ea6cb03cc26c9364a6f30a14189923b25514dd6268805f080a4dd29bbc05f26eb11b4223536ba6d6034a9b9c8970a0d4dc63af8312a55f4abc069536f8a2e)) (q (ReplayFast.packedGroup 6 0x2360938091011e030453f808d14e6232c0db89670966270c48a83831425245630782010f8a1e6c52d8a8924f21ca439185a714922a4c289867a91972084048808d14e6025445885e914b61e6c06094c88c6b170c51d44b3811a29cc093813d14b6253c2e3927887430b041d7408d818229fc30194d5018229fc3018127011a17e4544839f8e5212ca046c6030c66299c04689f70f8a0244049879d0f36270c52d831b0b5a14a41d0854b03632294435408d8bd62a7c30c87a1011a242c3e783b303620ea41cf82c1133d0e7e3958a88811b18d43018091011e208c43481b712ce0e7c4fb819901190e7e2f58a9f0122024c1cf83b3076e4ca4509408d922a02340d883ab075e0bf407381ff24be073c52480ab29b106c6190832713c2270a060c1270bd62a7c3d081b114b616fc06088c3118a228c47b854f0f821a4454440c1824e03040d88a5b0b7e232c93c8a730cb61864a5888f5104621a4451854b0f0252caa70c607093a17e2a59c091011e024c0db83a112ce27dc2f3c6090bcd52c62f58a9f0362296c2df87a129621f02a3bc6f11475232e93c8a730bd62a7c29385370a96299c45186251186196a0d8c1b128ee259c0f6894e8bcf06642fd41b18182049c048808f036220a446585e70cc1030606085e78b9228ea060c0c114b617ac54f87a129621f0447a88230bce52ca0d8c1b1296751dc4b354b194761bc45445477827a270c1c4894e8bcf049c048808f036d0fe6539861f0bcd030627c81270b7e49e453980c11186228c2a7841b2966495c52440c1824e16fc93c8a730bd62a7c3d08091011e030432b947712ce0fe42a794b10f8223d441181b6a96311dc51d43f9914247741fc5279812202542f488b58a5649e445a5477824e51dc4fb86570b7e52c448583f8a963024404988691146152c3c083a0a8ef182432b85bf024e06641fc890b1146152c2a7852728ee17fa1fcc1e90bd62a7c3d087cf07660fb41fc8a12a8ef52cc259c49d149103062df81270bd62a7c048808f0126197430c861f0c4a29cc5338537018223d44118869114606dc2a589670f0218241d094b10bf503062df81270bd62a7c3d080c1001a00040658091011e1f0425981b712ce18242fd8199037e51dc1fe808f012641944fb85eb153e284c1db906729bf0bf41f144b3904a22942a7876b09661a4423b8507084e536e43f8898a98b0904a2754b58276159aa58c19913ed22e629885f88bd752c453f94b514e6180c31b85eb117221bc0488093298a53549ab87410bf60ecc3ed839f0f1a27dc1d3871aa96b53143a094b529b6535c3ee83b3296229fc2f588b910de2454046809101260e7c4fb83db29bb52bc3ba54dba96229fc3318774a9b31cb44cf54b58bd622d4a588a7f29b218343058a4914b614ac3a087db0f66299c54c85ad296953663a087db29af1e143e254d58f121f12a67c74f01cd17aea6794c5296229fc2f5878529a71d043ed41ff83fe039aa68c13d0681533ea5894c994fe52e43e249e186e227822f5c091012a186431b863b14e6299c29685eaa98b2a4c3918a88a973024404a86030c1652e2a58d4b1151152e653985e914b552c6a6494b101220254394872314922a4c30386150c221d04539896714b61f742f488b9105221bca5c94c514255326a588091012a024ca6489f715121ca43918a4915261d043ed87dd0c320ecc1cf886d116e179c53987c5093a1e1c38c54cd8742532e4338820a9932a24391872b1526267c3a082c10f8a1e1c38d54c785821c6aa62c09101260ecc1cf83cf13ed530e2f4928d14b5530616083a8a97f0c6c1d054bd827a0d0aa5dc7d7075552e6048808f036b07c40da54b7a6761972a5ac8a50a9252ce2118a88a9632a643da89e106fa253aa57c4e90a32039a2f4c52b0bd152b617e83a707cd52ae031888b25f24ab497d800b04b952a604a84dd1191529e04b80ff01cd529630385fea947015405c54a187320f22a1ac107286922163ff8884a0f303d407580f320f1527e14f840508e65276223949ba72201ea8edc4f30b1a476c2fa81ff0c8d52660838810a92f01842ba88f124620572a4ac2eb07de0efaa49c03f01e60a7c23f807aa9231a0438c548f85d60fbc4048877077d523630781d2a91700fc233844729134e4403c5179a912460423e9178a913119c238917ca90f012405c54858236058231fc63f0a6e17e2a41c11b0339476e2fa91daa9031d9434e8736a8ff191ca3ec7b30fb951ee1a48154a8f314dc30186330bf151de08a81bb033903be124824b06460cfa022c0ef008a12d40525475833a068409185f8a6070b2c1099302a7bb01649ee52af8122018c17a81df255d4d76177821507320d3c9ae53ab8d124eaaa39c031022e046422f86c18d761b043cc54718f3a1f12a37c611251951b630987c4a8d71ed43ed54698c7619caa33c41308221e62a32c1c50f89518e4468444a57f024c1788399257d518630684c4a8bf4acc12e545d85124e2aa2dd38d085d51662738458a8af051c30981cea8ab235445a85e2a6bb4d7415d54538e9a1f6a9acc21126b24acc12d545189ea1162a27c31f06795136279845ea8971ecc31d87dea8931fec44f850aa88f1d5c3ed54458c1e1f12a21c75f0e6d510600c8082a87f1d0438e53df85de0854049806325f62024988884727bd50f630a84c4a877) (q (ReplayFast.packedGroup 6 0x3ece0bb8fb2ab674234ad9817b2b6b05bc7d155b380d2423403395b19f6605ac7d3508d830205f40b9908cab5f0984409815cab4b038c06b95a4ab5b156c3e2527da4fa23029b3c06d00d601a487f834b22c93fee3e79367121d257613d8ffa922f257448b55ab8c0a1f12ad4c6150285569e0358069063e0d92ad2d26f0a390a5603595a505360a548a255a580d6019c7f2828f1fb9568e035806907a60d7aad0c7f7111211b4222800700f1567e38a87170d9152560ec9494ab3b0fac1418312ab370ba495b52bd82e64af23f2c7e504b9566619383aaab2f16240b155958802118c22255938422564617b825ca7af4f5c44d558f809e0222ac6c8811125562e9138458ab131ae4a905587957a2abc1c18aaaa70b0c049c255858812129aac1c64107cd56063da87dcaaff17d494a557da51e09baabdc3eb053a0c4aabcc5e103254da60f382f926d155de0ee810f02b955d603081e5101155ce29c9571882e1e62ab7c5f7240d55b61778260aad7078c0ae44958c0e125431f554791b21cdaa9cd5390e6d49961c5838118352f761c78b228d7718ec9bc944b0ba2232caa3867325720d4c297879b0b3615848ff86bb0f311df6340877d0ef6524438d8489056a178c932839a92c7258cab58ab9025a2f72ab5c12902622daa4b1cb0b177204ac6ae4917922e24e4098892292bb55ac4ae812d12c555ae0958129136555a603481630052039aab3c06b04e200ac073556595ba02845564b2196421b6458f55638e8e55863d887daaabf1e8c3e0555d8a5e556e3dd8798aab3183c33b55578f6a0f4c3ef55558a6e17e421685a4aaa71e843e05551893a132aaa7c7bb0b35553619281370681552e30f85e2aa9302d416f542d813a026ca165537812e026c852545faa622642877d45f00f54386877834721c126464c89417aa6e268a949c7b1252525ae4e4813112d5413e8f589b4a097505c82784ab2095505e25684b121e941ce0ea9416a0a7414c1a59072a0cb183483255478a5e18ec3d9859eaa77027404b802d003254eaaa2c78311521522aa1c8a90f05550630a84c8936b1cb44da553fa8fe1f823e6c7310f9926464c8872b2a7e1c9c546553f81ba0fdc88783e6aa7b1cfc3b950578c06415a4c8c99106fa24824ccc99d133154ee21984ca933b1ca44ce48cb8c1617444655539917e20224c2d53913061b644c255398dce1bcc5455065813a025c28984c8a0af027404c86370bf9291e04d9057148e06ac0d690a2948f415c04b809b206a06a483249b58e56291a4b2c5c124e1257e04e80990c0a54e249dc95f12ca2494098893a92cb04ac09489b492bf24644af812d12c922ae29485af0a95217642e88aaa8af025c01480190132515c0e555398a6217faa9bc72b152154d601c8076a12f1aac3cc5057812e026c04c9057221a06bc84b5533aa6627ac1db89d2aa670ed4511c3bd144554c604b809b05bd549e04e80990a6e1904300510f813a026ca1f50a584820b82833c0970132416e82d9527214a06b4833505ba0b6443aa97c63b0ce954b629184c8a233187c2f2507fa23244c40d5907ea6b7027404c935aaa5700a40b055298fde152a486c8d51219426e3a08774a0b7426c0d7905aaa4f06a40d59038a0db06b483649f38c3e27ca62ec2fb044609c2629cc5d18a6107c6214229845208ac3cc51d3a3a616cc30d95259166230c32e552381260b9c404552184360a94138551f89b21014226938909255476333864caa37137420286a5089954660879238aa2f025426d88c8aa2b03b407b8f92aa27194c3175511874e0672a87c7a90f99543627a845caa1708741635509806253ac8ec8142aa0f541c7fd828922ad541e14e828305363fba741c6f10dd63a0aa82c6df0dca1b6473e4907920e23caa7ec06929f9540ea7880e701320ebaa80c4ad095640eaa44d489088953fe8218175205553f603685a2a9f713d43ed54f9820e03fc82054f7890611e487b54f580ae051aa79c6c504ed53c604d82fd01cd53be086810f205948e60309238a9db016c01a54eb8d061ee43cc54e9815e0b7aa73c2e70616210c9a142b985ce084c16582b8a9cb138434e8446a9c7039406d94d984e2532600e8082a9871da418954b982360592a59c58309e61172216c4ed08594b7e0eb92df02b552c61d382fd07bd51de1d39258a6770f2c19383a8a653185405a81d2a4fb47743e5527987664cea92fc34921b92a7e29485a90a9529fe2948a7e953314a42d4862524fa152a544c65d118e243a53fc5a9264a152c539c8a51219299e30587c494b7182c2b04a498a6e17ea0a5c115033905160a5801b028928ee93581b693870ecc99248239046230a4cfc6090f89259e17e83e4886f14c42b0442d881e11621cfc42d003e10da060c1010175023654c808d073e296c06085a712ce158c2978a3b0b6e299a4b3c39f14b62a243088729149118d630f865c8bd718142988562873f18d4060ca89073e23d42f58a9f0f4203021fcc49d28f10e7e4598a890bd62a7c04880950e5229241cf94b90c0e0fe453f439f95121cac4cf8729149222cc0468095011e497c539839f251a296c3e2879d1e723c9c4e180b50262259a92fc091012a530a549c321075d284e298856693ef0c8419f49e18f7616924a7c7bb06c524562978564919714bc2b144b3863e0d02060d4770f81) (ReplayFast.packedGroup 6 0xd82b52c5bf0b8639e2b51c5bf0b8639d2b50c7930f1a166ab4fc6f70f815a761b1969b8236067ab4cc7810a95433608385229a170ddc685476d870638ca3b1c76d0ec64332756c61f0c4a3ab255fc131025a2afaaa5c52b2a9515e62a4857908c2196ab4bc035065e23be29d879891b723bc46d569582260d92b49c53b02be2782b48c05b08655a3e07d9372a4c7498c3e0568d91622302b45c4f10ee95a261b589e4acd759ac4d556878c4a1972b42c42124a1550e33f9542ad070e0c71156819c6e0e0c782567f870638b296fc06125bd59f635091deacf716f42df8e7e95f30dec57c567983da2ceab3bc37107120e1c562567586e22c72b39c5bd0b7e16a473256719a5e34441bb8d8cacdf2ab41b88abcacdb2c4457e837715f1533618d94cd036d59ae1bb89a6acd30ddc68a566787ee082ab20c5bd0b7e35120fbc0f103ed527e26c949ea7cb09149f252bf83be4afa983c289260d4f2608993c8814703b405155a181ea5682acec2eb2b394af614492bcaaf70bacabd54c381f6530aa89c4d52a254b2607b92c8a92f0794a4b54a185e25282a40c4e1290151ce27a9472a47b0a1c91e52a985d24aa2922c105248948d607a9234921303cc48453b989f25902052c03b2771010e02180a4aba711ccae955e3abc2578aabcc1e12af149961c79264aaa3181caa8555d8f365572741c6d91d0551ee0f1947a856f0bc415b490581f22412481c0f71205240626c890091e30194478565f8c12597ab13c4d12c4d3e4e4658f92aa331854a8c553b8c1a54ea35dc7b30d7554560799514a9e70c0ca79499d8e5a26720e4c051039147a617d91e8accb016c21856638e061162b30c6a50fc9597e0cc85fcacbb13dcb2dc2ff01cd4fce27993f2aab30804aac5659864e0d82455c12d1155595e1e99580910f221c000800d2911595610d8272aca723240068444aca30d2cb25564f81e61f92959c34b02e60a24086803b2c9e055406680c304be4acc03b564f80760a2440a922f255a1fdc12f80c5277159363cb8364817b040405e55c985964b923f2d5c90fc9592e108827d04b5592627b87d90c9555b610a956cac8f19045244afb871e0e0c57d511582622bfc2e18b10a0db2acc55885c31579418e831906d222959163d787a50f563c227d1c17f1f45590e5c78b5f08462db2b1cc6ed2c711b8637686e10dee3bfab20c46d2be51b8e37186df0df2312a371cc4f0dc63a12477c21911dd577eaef8d2107122cc2aefc383071e2bfa46dc2192042236c8124219abbe0862b1fc13114fd58f63dd859506c958eeb1c8e7f0df23122b1cc6fb0dee31ca620c42308423102b1bcebd08463a9236bc6d70dda1bac74255059cfe541473d557f824655fab1ac0d1019e096c409c81302b558ce10882f504b5521e07e9486ac630874125562f8f324e34b16c6850069477e3d091df0f9558ae20391eeac532c9c58983711735589e20184ab091558961d783e6ac471acca28562185ea0d1c924561f8206022ab0ec18101e201da023c04708ee1a4c213546b87c651ac1ef561b89de17dc32556198d0e126c38c4417813a01a41ae8355251e1e6420b8034ac2f086c13b561585820b729a6d34d0325015602a80b6ac273ec40b99092ac2316bc2da85bb1d69298e027921294ab298c52a85b314a1298e2df85ad14c556463529590ac1f18540e9560d8c22159ab05c52b0a91406e108901aac13069ca8856078bee067ab02c66b0f89580e0eb80f7247158061a294b0abff48c422655fd8ad6239aafdc9b7087e2702afcc5410f31418e0d781a920c53e4e034806d0b46038c2f58f930c9557de0f2857502ad57d625b91f10bd610baaf9d5f308f211fc8db55f3a34e12148d555f18c0e1322aedc027002e182caed55ef8d420a1c17480f72956113400680132b353f562ee85db0c2214bc2b34fd39fa23f542308fd2abdb11847df55d388d6574a3f5c34f11c907de0b681f700ed029616a80a48a131fac28455eb8f261e342d247ef8fde1f02af4c46721ed579e079828505d2232491c87f1000601daaf2c46f08f6401aaf1d5e32352121c8d555e388fa11fc8dd55e188ce11cc23891b2abbf11c423684732385577610a92b6a5fb0bbc97e535984fe4d628ebc2b523ad576e306842eabb340642319010abaf0044226501b84f6566a7cfd01b09623e7aaccc1992b31086610c8483090a46ea10cd1b5090e46da10bc219042e1f9aaeac88925f248bc97d800902ad574e232900a9fdf1e4c3c685a092bb25747f755d18f3a47aaae7c891106d1b4617a93808d9b1b443c686cca22740bc835c1d72055417e82f9113035a41aa82fc1af0352417aae6c7a10f9556f624e8718aa3302d42665389880a546c9c4848a9f8f10142454fa78d4a1cea7d2c1dd2a313e4e3d995bc9f233e447d38f8f03563e927c8cf911f2606b47e34f91835e06a47c855cb866e1a5aae4c013000a527285bc52925013eb630394709f5701b47d5846d08f242da7d5c06d00ce3eb42308faaab6701a403395b2ab8f1844a3855c58fe24b0c22255c3804e005c21951bd80da019cae191bd090a405aae1c46d08d640a2ae0c06d00d2019c80b817321fd522e200948aab7f4d5418755b781c601b4034864d2b6e192aadec06d00d214bc2d055bb840e42aaadcc06d00d2019c8118fc30ae2405aadbc5370b41)))) (q (q (ReplayFast.packedGroup 6 0x3962bf4cb550b562de2878d0f51f7611b487857e786da5cae1b78ad6ae3705842d04edb8f421e9476d566dae5659b41c7971aafcb06642ff4ed58f523b52bf1cd3124ca2c42b59c0d907c9363eb598d8e846b08dc11a8c0aafc3101c22d57df8a221464a8157bbaf763632beec2b12fb74d8c15657d98db63c1abebc6f10de61bac62657d586e23212be9d7b106795f2621197c8afa300640a3975aaf9f0e046b057cd8e921dd2be2d7c5138d5f2e06d864eaf93108472657c787b61d3c3ee57c5ad122872be1c72b1925268639589a0aea70f6cba983a88a1b145428680e6af83184c2b14ec9970a16ec764572f8b665f0293bc21d24ed5c4eb89972f1a195c4e1b89712af8317345bb533783d24cdabdfc37107122c72bdec38f13555eee3768d44af731dbc95857b787022e22bdac7b70f3258b6341962caf675cd401a5765871e2c22b5cc4290acd4cbe02d84310066092a2bdd32f0af51e063c085e4983b5ae460e575586fa2c3a715d7552ec935d67158d74af6308f41228034acd359a41b883831b555ebe6c78e3d06d63792b73d6e71c2d5eb629c94eaaf57187c5c0567facfe35e26aec3831ab920a64148d7caf531d1c3b956e7adce354a3fec87d0ff95e9e32287daaf4b03ec3b482ed25615e8e3ee874d0c8d5e8645688f2af3f108c2108e44a66b1eac296862b266a1f3a544ca890f9d5e7602b939aa4fb49f432e4ce98c3e33a25b9c61f0c4a2dcabb6d76d0bfd095e12b9168af3700cc2a05799a71a10c2bcbd46708bd5e562cf85a109e6192abc9c3032af95e4606d864caf1f172c72c553f81ca0bfca9f578d87222ccabc5c38d18455e261bd8b16af0f1ec43ee57858a725b42bc1c5390f315e06452854b024e0cfa4b3c3af12ce0eaa928c7a50fde4942ba2c5372e895dfe47d88d10d4d5df627c86190cb525960968964aef714ac2f241cd839a074407f80baa23314ac88c56e580d201ac1b24e5b9cb65dcab20c5bf0b86171c5a64eb79d6e0ddcb724eb7981a0e346804e5b8b82171473b4e199d6e172472d4dd79bae16f46dd4d5ba572480269ed77b1c3122be4578d451afa16f46b048af9a7a59044574d3d9a7a170c6ad577b8b92380a6e4cdc90b8636d2bbcd5df1a8a2d541c08e0eaeef0e0c1c38371183d5dd61c18387158d5dce5c4977196aa16f45b7437f86fe2b5ab36d7552cd95dbe2e48b46aedb13bc326552d812e027406a80df2a595da68e1913f0cae471ab39c32d07515846bb496732ec22dbcb088eb0aed35dbcbb69768aedf3abc75a85b71ca55db62d685c31cbd5dae22b86ccaed339dc2d58ecaaecf019c03582b0aecb2c4468983751a6135be190813d067d35966b28d770c3635ba6b2c6250c3e3592bb1d763161216ec6b357638b9a16cc58243ad8132026c1d657618b9a16cc2e48b48aebf03541069456aebb5d742dd85cf1cbd5d765a685b716e90cbe06d8646865b0cb41978034aeb7026404b81d0aeb308340e75755aeaa5d5e1f4972b06d60e045925755ae5636a41b78b40aea70bfc3ee5751883200d24f4c37113d15d3e4f2836f12a95d361b78dd6ae970e2457b5629871258a25b1c38916c55d2627e85c90cb55d1e27585229b4320a41b883831b415d1636786cb2e8713d422b57418c4a16cc8ef573f864e0f641d5573d864e0f641d4573b8c4a4a2a4e1d1dd13855ce60f681b29d87187c7614e2b9c560e045c057378f3651b2b9ac7b90d0b1a143cc4829905238bab99c62b0c3e3b2ab55d6ab1a552c361c78b0cacd359a4699573186ee340ab97c389163d5cb61b8838718495cae1c1837107122c5ab8fc3832e3d5ca627e865aae4f120423d846f234d5c963158ec8ae471e541d4572186de3712b8fc38916755c763db8798ae370df4680562f8f7258bab8cc6050a62016c02b8566a4a7494caa95717864e0ec2b8ac237046a2ff2b89c37d16155c4636486d30e0609bab87c12d0a955c362de84210a915c2e3948d54962734cc1c78b12ae131024b485659879609acb2c5707982e0dec686570586e2326ab81c383186d5c060958b12a0a7028482956f18c1a5bc2b7fc8d711155bf680d9032ad53169cb5456fb8c4a1f2ab7cc383178d22be2e48d368af3231c45788a90f5614a43128578adef1ee41b256f58a6e553ab4cd699067119de2898676ade70e0c64c56f18a2619cab77c6d50ee55bb63988774add7014c05f5571882a55c2b69c32707960eaab2cc7b92cb1367602980b89a0f341c6b096d31c39341e6ce8d0690530dac6eb41b590520ebc0c481b52dd3027c16f56e786d63712b72c37b181d5b8e2ee954eadc3521c17156dfa4ce1472b45c4e52d155b761e583f6adb70f643da87deadb30e0c70a56d7864e53aab6ac3a30f315b4e1b58dccada31ecc3cc56cf8dfa1b9463756cd83e207ac5c256cb8f6e1b4ab64c3771cfd2ce61c48b38ad8f0dc41c38c26ad8b1bac3788d429a2b2c4c1be8d14ad8738d41c08b90acf359e45e556c18b9217345a745258cba14943e04ec38c4a3b0aa5ac611085652d2b5fc3771b6d5af650e8371139d5aee018801f028d5ae61c88b12ad6f00bc94a56b587060e2459a4d9d87060dc46ce56b39c7a0e045cd56b18a7200d2b57c3831c6d5ab61bb8d2c9a0f34941bb8d069a17342c69456ab871e2c2ab54c7b70b3523364668696ad4f1ec43694317862e) (q (ReplayFast.packedGroup 6 0xd248ac48ab94d261f452e80690046005c4aa81470bae054c09690928f9725145508aa52b4e4484071864d14ba29a4c3e806d00d601a4a36916b220e46e43e5890b114622ac4aa47cb8f3e1f3c3e5834f0d4a27943dc8a96a8db2a84ad385d2950b119c8d74a61928a2a14312861f14c14f1e4ac862512792a86ad38aa0a2432a943128a6895431e144a28aa10f621ed45348a3f152e279421f912126ce186cad58a74a2431e1407195ab0c8d2a863c2894501c61934a36806d00d601a40338023154a29a451f8625154227943dc835f152e0ecc1e5843f264a27e40ce90ff2b82405c8b2912112160c6c14493c710d20e6a550ca690b622a94312879f068a0db43de898b21be3fec28191bd0e062a8286fc06b00d20d241a390deb113008c00b8146ab4f1eecad39887ae9e271ac40c1310a9d569e3dd95a7134e0df449155a78f762a061b88389124d29ee3dd95a693bb186448349bb80d601a44cdc7950f1a0d924bfc31b0fcd2516540988112fe25141be838913ba26ec18f986713361cac53d58858daa0ac2c41c1c528e162065408391128954a6a9487c0b0ff1ee4ad3587d8ad6295452e85a9150161ee93f824ca9870bb4a6154a183be5282954c34b25515fee05a97faafcb1824bf2404381da010ac1dc60330755dde3049776886f181421b58798226058a35dc60b0d7554260199508a5ab018496a548f83b2523a88ac12b2229575603095d4b0ef0d1cb19587585d62024429957aa5ef1a94a8d92f704bd4bce35292f32b2161ce23c803f00f1568641d87f700ee001412e548982da5684236922f11ce004400194889f4b02447d25871809a49eac37c241056561b63ce9444b0d70164a2d586983d649aac33c241067910be02c842eb0cb0c9419f5863820e4c6ac30c7d90ee9533e101985c8e9b1d34a675287848248a2935c52b0256152c9359286b0bf0fdcc2ec3d501cd616e10183fa982b07c432e4907920e554a566cacd07120e4460a4acd96060e1c56652758c3e49d2c2cc71b23d21b4a83ac099012e41d2c2bc099013a17fac0bd5e3201a605c8125855a4260acac29c15f0b4260842cf5731ad4a60228bbc78f0f22049250fc957143e0e044e440fd871e0e0c49240bb81fa02ea757ceaf22ee0fc48984da187065cc2685cda11a1518fe304863e9c5759b471558518f2a1e341b1584f96ca173c728584d8b8e170c5a44ed58f423b52c25c6c30f3161261db8b148c7f18fc073584789ca14726e6c7b90d9d37266e48dccb08b5dccc21c1fd07f95cce0e981cf022a53d2770c059028d3ab6b998ead1dc160162c39466af07035c071851caeeb14e420c4ed78f765e0a57ed6451dad0dfe1bf8afd2eea6012c20d789183e0df4563578987225e22b5bc1d3039e04ccb5b54eb863e53aac1fc7450ee960f63a2871ab07718cc52458338c3e322abacc73f0e3523be3db88eead6f026401a516fa3d260ca8a6c09901360eba8a4d6b7058d41d606a9758983b027460e506fa0de45bc83d82d1229941be83782cb05aa41d2837d06f059a4522c1cc3b9076e325ac1bd6a52ab560d6274864cae8b1e3cba258338d9a5fb49125777832e5ddaaadc5372ab55daebf6976aa73b4e742fe58319b320df45984d1386f20e146895613ac2605f40b58fc0aa9f192caa74c1d881200d256ccad9183960be0ab8009119160b618283e695b30e1c1c48ad8b0571054253582980d2047cb588164b04f1e5c19f581382c60d926e4cdc90b92604ac12c2cb196d3b56b228ed4b0470c041384afdaeea2bf41c88c0eb04313cc22c581f8aea3e92c0ec5a70b465842c0dc31f2ab545ce8119173231624248b55819871a0e3c56c530782e64c1a1b3c36706bd30ae1c683771855605e2329014b02b5164a288776988f14ec0924c43988629fc62358139b5e36d42df8dbaaee71de4bb98772b0231ee4b528798aec3101cbd0575daec25d72c07c365301b047c3cc580b81b20f8ac04c7bb11dd601e38f8745058d5f8e0998034af430c8c1928034ad4b0ca4b524cf399aa33cc2de8ce6af1f14dcbfc5281af424a02bb9c4eb0a395a961958034abcf13a428e5541860609c2762cec5168e17347294ec58b8e16fc5a64eb580c6579a756c6251d892df67568b7c9cb7396cbb9978f1d69499628e8774950b2a1453c861b14d93b063dd853b06561e62759c52d0c564a0271ec61323b200d409a85629c3322bc1c18d3c9c0f3accb528e189baf02d4aa04d8faa9e1eec699c79706c12c4e6998b131b1d34ce5a18e3d071234ca589c383162537366eb8dcc9a7b34f47078e1d0b7a38ba69ecd3d0b8616fc7034eb39d163b042de8efa9d5f0fac1f6912e965f0ed45974b7d9d5e18ac7594b7396e62df43158b7496f72e0c30d8b7a910f0194443437fafc6601c932837eb00f30f41c28b40b00b49941c68ac2b0036004c01d80306e60dd456b5803964a0e2c61458019b5230f41bc8b40aa0f0e3c1bb838d15890a2ea8382a1053a0a2c7f257ff822e04643cc57fd86560d82bfdc61509955fe630485f8aeeb0e24bba57f7842a4afabfac0ab039d5dde29f85fa9daf1e8c76b4eb7aeee3adabf5c3cd01cd5fa61c18c828b5f5facbf485c50b5e3992bf9cb030b9e34dabf8d7f10b86171c57157f1998e173c57357ef8b86173c5b257d180525f42bf6c7b70d955fae7588b6f0b72) (ReplayFast.packedGroup 6 0x40c10655fb89da103c22f55c184924e6cadfc31f00ae0cfaadcd4ab088e569e0068013256d2f265e481f303e22ad25e4cb3703da2f22a75c7270e6d196e27184d70cb552ee271873ca96f4ebc155546d893a5292a2ec6030c6e17ea9f4c30304e94f1e9e38d9b070634129e3c37706e2348a9ccc6052c8d4dae07995bf00f54d9e30d865ca68b0e24642533189a2141a970c05b049d485e90b8ce0a56709a407352818d06114c367521799ba1bc466251d3827a49fa486c90d0f9d46f627784a6a2cb1e5c3c8859ea2771e74a75512187a20fda885c26b06bd43fe34086caa1db1cc494b50e9ad161d0c38c50e1a6de1dd286fd21707f9436e25285f8a12b4754156509380b6307280bc6412f1d3fb6174964e9543378471c836b1b112a76a4c84e70b3529e604c810725c129b607d939894c3017c9b54a558d7247f24f4c9f724b1011e255804693c70d2ca2e49dfa3aa52b436387da93b7134c2b895949023041403388109383103c38d868108bd26f604d82fb01cd26e626c8405088908ae163822b0e3126de08d9606935707949f4497b820a1994af344bb8202139425d80b9003e129a4b7c7410ee524fe3a0871a842f085c49f892312de269cad187cb138d25be10b893f12460df44e3493f927e2a04ba7493fab4624ae495892f07062552495c38907022872460c0f300f522ae34094c6842f176c071864d128a01a40338217115629a44aa85b52c2522ae0348067115624f42e69612915701a4033806d00d616ccb098959278e56e48dc916b220e42548ac92b2842f085c53689cb01c619344a28069115656e44608958915725149e383891549085e0118017042e051a2bec0eb00724dfa10bc57d11562984071864d128a01a4adc821712aa23062da8173220d085e011801712de25142d9806b22d601a4883892b2b72008c10b819f224e0774954918a842f1eac4a285b300d645ac034910700da46e42b98aa12b72085c0b681d707060e1c9a08003268d085e3d589450b6601ac8b58069220e01b48dc8573154256e489e81bb0386449c84380eb042e0e2449f42178b661eac8e9865d09b223048ee82170f9e0e1c957492bab72251403489c70b6659f488348ab928a038c3268023002e14c430285fb115615f4adc892b138e16cc0a08069220e06ec4db8922925756e429886050bf6251403489ab12f625a449581bb220e25544dbc16d227926aeadc8023002e16cc4b785310c0a17ec03491070046005c0a081bb037e44f4843816d03ae00e41c18387268d15f64db857d14d125ee011801712dd22ae4a28625115626da4b7c1a7028122ae9e3838922410d364a288ab12de17341a689ab12f624ba4d5c9b9128925ee4a288ab12de17343dd8377124d25be455897b125725142da89548bcf1e443c781992976179a455c8ab138e0d3450e892b137a0d34455896f1356038c2b5864d143a251403689c1227607cc4aa49c1869a035c10649bd869a22ac4d597c5147e1ee421f8a96935722ac4bd496f915625bc4bdc34d143a271c53487bb2d1125be1a688ab143a25142b589c7224224ae3da968891570d3445589ab125625144b78a050c4a28843da96bc92df1eecb5e48ab870624ac4a2834d2cd61eec3da88ab136d24ae1a6806b00d224ac1c18377134e1ee43da835f1382272c1d989070dca26ba495c06b00d226ac1b889cf0f721ed41af8a1114420ecc48386e513f91f2e1c497bc8d47138410892f28afb0e2449e434d93be24acad386a30afa0d343e5897b137a0e1c1b8896e937b29e452189e90a5a1ee454e9281251125be071864d128a26f44b787bc937b1e7c4de83b3120e1b544ed91bd1ff5276e0358067056225d24bdc06b00d2019c536838706e225ec86f89da93bf25143e595a7137316cc2e6893c92571a8c1a687cb12560e244ac492bab4e1a8c1a687cb12561ef41c3837112df25bc035806705621c0c4ef872313c524ae4dc81890afa0d343e5879f00d601a41af83b307961f3c1c4890b266224aa4dcd5a70f9615f407186a30c9a1e3c2fd86050c1229544dc47e78fce1f024dec06b00d20d7a4dcc023002e052448b85d7219d1a8e3e586a3069926ce0c593448fcf23f446394b68afb0d343e5857d0d471ed4540457dab4e0d343e5894507124f1a1a6c9452b4e1e144db834d0c3626e42be85292b5626ca2bed5a7136e25147f687b5134e1ec44e087cb0b661e7c4d786e5251210fc47d88f311a222b42be834b0d5219fc4de434d9fda1ed44d387cb128a569c036806b00d20d3435191652126436a351d5a71fda1ec4afd89ae869b1ed44d387b1138226dc2d9879f00d2405c35286a10f8223cc1a6834b22161f541a390ec869b1ec44e086a30f6a269c3cf90e10ae60d343f350e18fae1f4c3d889c10d4a1ed44d3806b00d2438280bc7b5134e01b403493670fae0d2c1a390e89fdb1f2c4a295a7136e16cc071864d139618947f6806b00da4594033901700d243fc1a58289134e25b486fc35f076662144834fed928a569c4db89cb0c4a038c32687cb0b6601ac034806728da3fb4ae089070766437c1af89a6acfb05cc491546d8f3e01a4033915913821ee44d38aa10ae63f0ca3695c188e626baa36c9a721be241a8acc6a52cf92a8686f9285069615ea3e5c7cb138d22ae31289ca8f97569c55087cb0f6a22ac4f250938fae))) (q (ReplayFast.packedGroup 6 0x51a691489f700ae6312a02c6d3244a1c628f3c72b15b545363958af49eff3614758c7231b192f868f3869696f70df45a94b51892e1c6259ac26b0e092aae3c5809b012e453416f899092d71b4c38248cd89ea50da2cdc36b1b75151e2fb8646866b4d54189410d821a0562119cd85183608cc649417f82fe0cd21b6c1992da50cd6c6783350f361e742a38ad716de2c440988abd06fe0db4592911512aa1e1c1fe83f721d207f4a0245478f361e742a38b030b862bfa2a3c3350f361e7456685c3066a0e1c5644545870e2b4219bc38715a50cd64b598cf15562cd42a38eb1025a166c2e18b4f166a25acc678aab0a8e3ac4096859b0b860cd4c2698cf0b4e632c3cd8ec517c22d5a19ac337166a25acc678aab0a8e1514758812d0b36170c2d387c30f360cd4391984d119a3b145a986750e062dea19bcb3512d6633c55585471d6204b42cd94690b8604b42a285470f360cdc5a78723119a3b145a987030ef23dfc289839e919b170c5a84337969e0cd63d0867f066e0cd44665469a8d22cd44b598cf1556151c758812d0b36170c5ab5469966a25acc678aab0a8e3ac4096859b309a18ecb20459b8f365dc45bc89550b4e1f0c5c4911531be166ca34867b307e07faa34c79b0a260e7c7bf87711f01166ea3487310f0e1e143c487730eea1c0c334859b085a1c62a34cb910f8619ec289933b8e522d8288acb9120db1c8c5cc4eb1b1ae1e745f2c5c30b8e2bfa59ac79b0f3a2f940bf8b350f365dbc5b74b358b4e3ac43cd8b3502fe2da2758c79b3196294259acb350f36613c7584b358b4e1e6c836817f16d62cd45b7506d8f3663543cd97be97c31f0ca25937928d254bc5ecc30530c52ad6100867495670b0499d4aab82fe1e6c3ce8ab3155644545814aab956604c45f0879b15565dbc5b44aab8f362ad4559813117c22aac3ce891712c6169c59ad8cf0f360e0c59a8bd90e462db25ecd8df07fa0fdc101940495671e6c8364aab95662f6455581312cdd2aae5ec879d222a2aaab3ad44b26f251a4a9783d530c52f663ce85c7025a04ac5de4ab38f361e745598bd917cb05fc5814ab38f3605fc5594bd997c21e6c0949674956b1e6c3ce8ab517ca171c5ec81291aad63ae448848cb1d31c8c5f958e78fe201dac72c0af05c5528e35c82aaa7234e4403e44c18982528a5f2c79d17c9637e3e186390a2219cac1ec787307963660988bd4b19313dc3ba4f85870634e25f2cd6d0f363ac40988be49ef713a43ba4f778c8a514a4b5d8c90f7e25aa5c5c09b013a1c7a5bdc77931962dea4b5d8d90b4e632c36a879b12d62e2c2378481090e11ec7bd8e5b0a32144c1cf8f771e2e484c00f945916f6637a7bdc79b1ef63c747c2804f2779637e4b598cb0f8619d4c6f94ae97171e6c3ce8b8b1cb1638e3948e4cb1c304043bc58df8e8a1dcac6ece7f31b71c8c74358d9b1b2636c2e185c716a61bac5a758db8f36636c2e786f116d5636e3cd8e550dd6395ac6cc79b31b2636c75d8ebf0dda3962c6dc12d31ad63665c88b990dda2d52c6bc79d162217146a258d582fe2dbac69cb11046e2e425f0c79b0f3a35845b7812917c163465f0812d1779633e09387c30f361e74bad893ab19b0584017827692d7049c3e1879b0f3a5d6c4b58a5eb1971e143c4806900da1682c64c79b0f3a1efc6b68eb1025a2de25c5cd45025a2d525bdc77316cb1d2cc314ab58f361e745828ab502622d925b9cb7316f62e2a952c0fb25495fb638797ecb18f1a0438d58c585820b1412558c381560b8ac60c6d32afa0d443cc58bf8b064892abec3012af962f63cd8365301e55740b158bb879e0fdac5cc14b29495cc63a886c8a7e300749f8565f88f245f2ad5d7310069455e1e983f6a28f1274b2f4fe389ee13bca48495d8a6e60aa13fc27f12ba3f8a13fd147050a09fc8a75147a28e0a448ab558db11a0a44c4752558f3656aa2bdc7a50c364952213c7ab0af61f3a05dc403091a56342134049809202eac5bc8cb0c161744c5ac0590ac14986927852924c15d663409758b167045408c85fab163184c2b354618a265182c57c73f29212abe04d82ff30c52ab65578abd06ee2ab2c56c2f504bd34ce3c78d32acc31a84adc540ba4b227dc12752f389c25982888c1d901f2202a834c4e708b9417613582ac835f059c32783d12b0106b60d781ad035241a20d7d05d035e444263acc75207942aea05875ca13f410c85081ab215531d685481ab213d1be681d9033207a1384108840108c64bca371c6f90dc531be6398c1b046e302a118c2310466361237cc6f918ea31c436f8c6e98eb1b643758c748df31b9c37986f91df91b8e3718c4f18e61bb463c46e38dc63a1c37dc6f51e011b8e37d86e2b11b00f4c4658ab853e01fac54c16f030206147e058a7850a5682c52c02f24b1628e0168430b143043c0ab589f84520b1ac4ec3a728e956162779584b137182c946589988e211cc86858978d6a09c2c4ac8530615624e2068430b12308a492c588fa6aa0c2ac46c29100ed622e41781fab10b1c9c3918cceab6b0c741ce417b82f607a484695b4b0fb0d5c1fa52a585da4a94a6154e784260b2ca7357c5a06e40c44209034af7b40e4815902d20664d7481a533f83ae4cfc0aa574f81260b9c16592a6ad7b0b9c1895689820a022ab3ec22305f609bab35c11b02c5593e0258146ac8f) (q (ReplayFast.packedGroup 6 0x411c3b480fb06020d5c07381031f1e0a6c9ce93032cfa40d2a40c405207e100481d8011000e00341ff88d3208e0bb43b480fb09a6019440580d310124dcc44f88d9103a211c254850b0ca21cdc39c86990d4a1f1c8199481208a5614b0d85df205a59940c99031072e0ae481a91e918ba0b2413c97a4a90303ec3b482ed120a1f24817903927620c047c7952114c24f5e148903091a70a743b482ed01f64f5c187869d09a6234c46e94ea91a71da417680fb27ae0c3c34e846b11a61cac37f53d785da212c4479480a5c340dc176876909a609e407d846d273a411c9eb945710a60c3c16483132af64b8481c545791161fe4a72800700f54b86979903306020fa410d869d11ae22fc380873b071e1f1ca4583e3207627dc97053d7a06e4e7403782b2a73b0bb407d827908da4bcc819876909a60a94818803d00f61fe43fd8853113e0c3c3968a6c8d470bb43b4827901f60a9c154903320621a94351959308c24c4481d884f27624e5e189938587e240ba9bdc16702c2161400d904308d211c48209331a3e63e3a986d38d0069485e13e9030a2a30be426b845708b215ac2ca85890d32411482187c903ce1ceca8988bd11bd44363b39036a1ff1a9420084e1089943562b585952cc6411429184e30f92079c9bd50c786ae4754b989384a12f4e5c2d246b18d62425a852c0ab03a53dee073874d1ef6514a84fc7b507b23b163a087dc9cb7396c806846d2359396e2308467203d2da672d8ec52c82173c2e48b68a11b0cf493f8e1580ae050a691cb5d17ae3a547468e1530d237d2599cb331a460e241c08e169a47348c1c78d52a0cf2bbc831c72d16b9338e3958ce29c6f5a046c34ce38e52338a572c72915c937a614f829122a136566ee8e37076a37ea661ccc31b460ef46f44cc387720edc6ca4cb58b0e15fc3cc4cad996a326465683bd198532d6c1c8cab076a32d282ac58d0b264a3a597c9d3165e2d0a593d05504e9274e4e98b269f673ecc7eb817321a93ece0c38fb2a0af03c49865055ac2e0aca5b8c9cd16e1413e2cc879880bb133402e861502893f96b52894e9fbb1b14a864b3396c22c041c18b329f2f540485d4c5b98b6431c258904098b712d4255903e986b0bac5304bbf81ea4f5c5324ba382da056a5d0c29718912afe3ce821b04992a9e0eb857102b52a8e269865908d2142a54ac01f08b118f631e9452951b1ca462d4a8bae06305a53ec051029129ce2558a6531d62262538c059029129962559330851b0bdc14692d894af0e346244a53809e020a50dc79d06fd0bce1798738942b1cfc87f4a01a4725754008844493e319bc9b249d98bde06824e9d849162d273655f9701177d26c608084c32bcd26764d8899c938b1e543899624936326c40f981ed174126c661a81eb174526765688ac703e22a9a140c121033909fe13f82811f2e267413f82811f2e3f824d6c72b196d0a666079715186d0a0613f829305320a047f2499d850e3f724cbc72919892656539960a82f742340bd95b0930b11b4230901092ef11dc8da49538a5e5c7249bc13d0c265d6a49ac9350b5a16fc532493594a616cc52b49218a5216b42a542d385a62482498c52b0256152a490d42d1546248454686df1515248654a8aa285a724d449b809b05a6254c49095372eb224c2490caa3071e2482169c2d3126a1e748274953aa6225da49ac93728ae0b4e4c28aa301360b4cbac89bf0db22712169c93705a600845518a9312a624d44ca927f0042257c06e809701320f7c83389cd133a27c4496899713f5267601080dd07be419c4af809701320ed44e989d91252265e82b95270b8e175c4d64995954624dc1698021126a0e3c48c4935926a254e93f9144926b026cbac893485a70b4ca98895292ef0ff44ca49359546283c36c8a1485a7261416989bf130a2a8c37889b085a72a8c1698a2f0de229c2169d065133a2a4c49b809701360264500893512c227bc0f6818b221a41541698997214a25da500caa301361b943789759151526b6831909e933b2a8c51986f114f926165518985129a1bc449a498587122a8a170c09701360b8249bc019005624dca98824f15461b544c289770dfa1bc44c14977954628dc3798976930b035400c98549263261455140fd81fa24c41c489ac92a726d44ce9216926f4e745518937141e1bc45004937954657cc9ce80d5041a254c8328aa3071e1ca449b4953a73a2a8c50d95f30dd60e3c4a955f3871e253250dcaa3141e1bac50d4a958db21bac54a539da28a49fca3880d5005200640e282070c16050a8a2ca9328bd3ea606e8a4787ce0fda010c95f0042025c0168029003200ac0a181470c125ada511c0df013a02649ce41cb812e02640e5809b148e3ea24f5ca932a6e26424e9c9eb1446274a4f5c9cd076a27aa851c7910f2a1b22847c26b056127361db83b91399417e36a84732be5291e04d8a472146423c0b689189f3358143bc4f97851a0a7c14c914498eb417c63a4f959f2e5dc47ca82cb1f315dc616682d11fc12a8e5489771153629043768aa301365d62c26d0310d2640eabdfc64d0c0617faa20c0d528813fc629785d10b413f7e97c84469527026c04c8a929f2f3e5c7ef82d51fe15cc63d886812e615dc636d8a40aedf14dc30056d384d61c0c15646858f621a12b37c0310a7a0674a52552f84820b729e9c64127a5) (ReplayFast.packedGroup 6 0x411481f809526ea40bc0ed86571192225cc75846114c640eac76c3f103f563ae269850514c654029bac09509a601949ce937511164be495692fb04b607940f08345319b40aca42902ca6eb1014c6284470d42411a61ad39d00ca40dc07d8291007a01ec3f892c3258e30d481982e904225a0412d9049068a13dc2789045207e545c4dc81e503c215ac81594b9205930d69ce903701f60a4401e807b0ff6227c3fc88530fe24b0c26793750d32639c82484f709e2411481f8095137215ac2ba902b319a59ac1ab902d2072077c61a58e7a06e0a4407d82ed25c21da462e830f059640d29bac4cf01f64dd481f84f120921da4313c6270a15583e08194f91f1e4e74148803d01e957d60b2902aa993086c81882252991301e81a9031206e0b6c165960e844b3c8400e8033044e0894afa8223045e036c0818105206e0b6c603560f85263022603c223206a0b2c8219041205e19640198f2108ae116482a86b90cf2411c1498c06abeb32d422b80db0105575e10d82a304e115b6147856c954f137cb0790448adb575c8198177154e15b406280cd01a20b9c176815b206a412491787f7311a3e3cafa904108d226e4b1ac715207d2a9e0358889111a48bc3fd9577154e05640ad902d205e000c06181e303ca026403b9039208a3e3c180810329b22044910904731ae41022b6d5d7206605dc2b68f8f01e611c4c4687f1101a05640ad8011019e11122b6c1772c6a134c23480fb088a003496f902f29b215b48235635a08257d427084df20924114181960eabeb169caca903b009e47ec153904708de26e4222903f07fe57d2aebc17705d20d2caeb82112c964124b1a883b107e4b1c917888d0fe255dc553815902b640b481780110006030c0f181e50132111403b9039208a4e747c7830510224102a6cd5692092040c18186b5054e5362ab4d569206d637e1cb83e6abaf0bb427097150d4a0d2c12f883b107e48bc44695d702b155a60818a6320761004ab491f301061a8c82055698206298c81d9569009a40c4c349033054e022ac6ac2b9206961a613d90ff0d4a222c9569592aad3040c2b59569205663545318401207555a62ba9569208a13a481b9869208163560818163003647cc04190410d4640dac62c40509b226e422392af20921a9481982a72c3d4abe2b598c52ad24abc81555698ad6040c2b88575208641149d886672742191c2ea861314254abe08181632cd6059cab4801b205a0d1418282ff060647cc0419037207240d4819904104f203ec10a92aeb18b15ac27b90450aea40ac0b1801b2429536e200939d09a60b4cc6b8693206e03ec3b796ff0d4240cc18198c509e240fc53294db008d6316081806701cd03d607a807aadff5bfc223456d8ada40ec20098d48adb0b4c0818067009e63540068013080a40fcc6b98c509e215b435090330606039a2b6c103273a019c269844b0ad615c42b6902b208a0224b359569244209e48168303206e40e40ef903301f6566ac6ad8d531af41244699036b1ab040c9ce84d3318a111c22286a10ad615c42b690332056411418184f72ad16316169810300ce222c95698d5318a40dac6ad2f911364e7426984f7208a194c81b98cf81f61dbc28558c581ce0b9417f8303206a40cc10a86a1050e0972c34d3b12076100446990470d46587a9cec46d08c23e3c46ed3b120751a8e351939d1f1d2126165827b061d189e23684e111c64dd42259481207e189c46e904486230b9c04982b90596212498088d9109a200c17983bb0621615634e903b309a1194a7296ffadfe1bfac27c16f25955776031880b256e22540098492a61b024caee45f580b63c840ed81d903ae07548229039205640b427486650b0a01a404c811b0c9a191ca5c87d70bea0d4c10f930cb0930604ad0882f257a07d481581a72ee20d1c81c98490126024481a902d02365442c24c8c9256e1fc4002961cb073024c04a9035207e1394a78577184be4924963800131cd5d6e02691f2ae2b0a1c13d8285208e40c47c7970327664102b81c8d3208e5a04b80d2471f1d5ade0268088ad0303ec17b828508da4bcaa13c0f703b6509ab20c4e900ce0414a7883050fb2488404e82d3208e1dc4a17560f89b2134c81f9041013a2042aa3c4b7207506960d290352a8e4bf20d2c4f300ce3c8417e94f1074e040cabf902f03ae40ac2ca81a5290652e42f7835b214a627aaf9c38f3155509e3b3869f050e0ba4ad8800b284d551eaa3883eab630ba40319538ab0b22fc39b428d8d3e43bc146557b83ce077c82285f72059549e820869905d243bc169806f25b2134c26b84d5207a4124822806d291640bc084922120721fac8158595244943be000800b21dd522e34c84f300da1b143599033208e0ba414382d329165264073904102063e3c24295372a4e40faa9bc09509a24b62a93c4f300da1acc82382d32916039c0818f8f0d8a40cc912859529d74aa4815548b8d66411c3629033050e1a6418282ff0e9640e481a92fd2622213c90690410ede55ea9c0d02b29fe4e024dbc1e903ae0754815902d2c1e26da536cf210f89237626994eb11ba223c97c8897088e29b41ff8013080212a4a45903aa9d70bb43b484d30e6d522e277809d05da1da426995850bee40b4b3281df03aa07748189039205e40aca4590330d4a09eca13c737284e0972a45c06911a6))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec8188019003e03ec439941881f709e496e9311110203ecb19856b206648948f782a7207e41048238403008d03ee03681e300c255dc0ad956b205a05bc0b980090006003c8178f8f0fda4ec4081904526c6022c81882792cb621cc43b8833262258cc81982a7208e40dcc2682eb04720b2c81a89bd099e139c40480fb2081596e0b98f8f02de40bc081808b2426007c9b1809903c640dca0cc06d05d60fac1e387c9209213d4a28962301ce09a4156521980ce026cb2d4aaf8206021c818827930ee20dc98090372ad2412490c903505fe026c0818067155e41049ba80e6a433040c04382b920610bbe033810329e240d404390312c3e40dc177821104f2094ca0c825b106e4c0415c46218c4240cc15386b929c5188627684e709e6133c03381033242412481b82f70206021c818821104a6018c81f8095208a410414180fb0ed24ec481d95012832096c41b883f2622224444f92fb2c4e188490c5921860a588c27a802d01cd4f3e16986a10d3e40f49e79048a8330d140819033069640aca0c8160b23f1a64a9c904105f640d404990370606412403082e52a46232445f882b0e7a561607287c70f92411432686510cd21994817904307de05c40fd553985f640d404990370606412403082e501f6135c3b49538a2a341243b484d701f61a6417280e50ad64544815806103c6647481982fb206a5614a91591d83c601841a795af25f64c2c988800f04c156be004800b2b5d646e3b480fb05ca0c0417e9033206a5c0cb8a903125fa48ec424515188a64542c8cc093042a406cacd903104f20a14a0e8f8ead1f1da4b475917856a1d54c63591585b60b2c1488bfeb2271d7c3b48523208164460eb81d9321f40ac1ab9038b21b0d5c0b2980d823a6032c85c16d27830584815534385ce0b2cac693c1268557d62b585752be963360f281e1319925ee1808f21005e04844bd879930121edc13b497b821600c4017814d013215ac180806b1e421e3435e827104ee09e41a2990b206a64340ac8815102e214c4469451207a5a4c91093ff01d21d7c3889037207e25ec4dc902f273a53e2c86d02b02ee05bc0b99043205e3e3c3f68103279a1692c85c351074e1c4caad980925296426961880d32120d141ab902b02e6056ac84d1e123aa40f434c86b50896641e2399046b20b1654822520989aa4822c7fc7d90e2a55febdf864e93b30e9cabf8f21044663fca7991d529221f14ab7861513b163fe790835106b2519c3cc86bf304120060368801206d49a695e903290030e9cabf8f21100240fc91285f70b264a5438b9268900363fc1d3957f09e653c407480611e420254268880b112a200482193f3320740eca80990188061232400c0e900c2134404a80d3105e026c0b88659100207ec0d383e92a2252c400d80310d026042c7fc061085a6084a59903f0062410ca888171034e2002c7dc0fb206d59462b582f731fa63ec34f90472766594481858fd907648bc1a5815ab1f70bdc1a5825eb1f3003c12e521784f20414a0e9216b1ef013490b582f9136225c96e982eb1eb1ae4a718458b09f0d141ab984f205563ce3e38345072e0f6481c83ed078563c623684712082199482158ef872e63ae0d3819cb18b076417588c885e3024c17892faa7c7031c06793e2a9db0ba481b54b989d61f64332864ca7c7134c26884d509ae40dc81e903f208a4124a4595faa55f0a6c81b5215a71a53b27eac06b1e42623403b9031006e086c01f8035271a40ea4ebc1872d3525ee1f896bc8fdb4ec481d866727c640f4081897b20821184269840100ca019c90a808b26c6006400d827920624d2ca6d902b208e55a41539049206e40cc91092af01f6625c1a5903906be11144eb81e30fd925ee7ea897aa7c7160c2ed46a380ca134404a80f90d4611a45319043208a40dcc4b8aa325f6232440192f9262222449f14aa383ae0754815902d0b0a59aa351c0f903d2101403284d1012a40dcc4b86a31126226c97d81d903b6075c0ea9039208a40ac816811b29722a8cb4dd34b208552e626887692092124c2ef969b291a592294cc35720651a8e268840525f2111c34c89b90ad603e40328095312e1a8c82281db0cae15d446480d32056225c45e890531d659ac3af876901b2036c81690490eba17843e3862c8d47134420292f9088e26e42b5931103d2019c35181d903ae075481c902b205a0264a5c834506ae40cc35282832716412481a87d924420e9c94c46a38d465bf692390308d47625c032809509a203e4464884b080a4be42238699262207a435183f1051e4a946188313209263bc1fa53e389a20254425924720625bf481e8405318a40bcc7886a30ca2563c045903b01b61184b1389b90bbe4f8ac62d39d31895bf6a5986990d725bf2c78d2472062134404a889710961014351958f2076540423085048d47625c13c82a70d4640cc82483f130ee406c18990390d3263be3af93fe94c70254235904708c240ec81b9897273a40bc07c84d300ca076c40488c9255a63bc06d8a62b12f0b9417382e905da40d4819904904460a9cc4b58efa73a40bc32b81db080a0254230903b08d6411c81b804f01f2134c032884b0112491c13c82a70d4640c4819904904220fc4c3b82e92b360c4c81c80d30d3210fc3af93e7117a1f1c317537584f6084417484d300ca03ec06d84f709e2) (q (ReplayFast.packedGroup 6 0x40dc176876701ee0fc4aba885306251fb61a490388ed7575496f8093001a40d4226869918b91a6e3b383128d2707a481c903707ea0fbc1a48b168d1b504c81d457780da0b4c07394f105ca0c0481a9033206e08549e7825d107e2364a07457381063e3a2b7c223078512ce27a845e887b10f434c91d507870f0c81a443da06e11cc20280d1088e22343fd8439018a0b4c36a8f2105ce527cc559035006e088c8ea86c30d7a05cc81590c730525b521e1c2e7206d0bd613c830309f20a9c15286b51f1e40dc83c9031007a0bd481e846d09a603d43f887f70ff24c5443892c310fa20bc42983c1186a13dc81790450302076c1f8865703f50f067c79079206e0c0c3ae87c7057240d48ea8715068a40fc20289b90926177c1e1902b06ae40e41f582eb07820c2c1cb82c923d10f0e2b5903700d615b42ba9043208a26f4323866702110bd601e86b509f213d48fe903b08f203d43f8931510fa0ae481a8715207e316c268990085df1da481b42d7a0761004c2a4299854e06de81b88d3208d044623598ce81f7044407c9039010a40bc0b781d7020a03ec81981b7107620fc91788d902b615ac2ba90452c821994274920b0c9a4124a76875f0f8e3e9a0dbc211020a019cac8938b209240d427594f081f70214817816f03ae0c0407d82a7206e411c07b83f105a62044822857502b6205440b885310ca22341ca82990dbe06da14cc44b0dee06de16b831481f70c040828085205e075ca2091fb0106204481d801d208a100413885750d3257fc0ad40f981f6410407c8111851e40da07cc065010a40bc0eb816f09a603e41a483ed02220bbc40a92dd10ee219441682f1072a0e4c0fd81f50cae06dc0488298836f06dc41091dd10ce52fc1df83c305f25732177c085205e075c032815500120a6606982eb206d0446042902f01f2134c0b781d7245e20bc0ad8155259607d42ba85770ae6042c008811129de069c8229607036e40fc41286a311aa411c34d868d0ed611acb7f42978692084413e82f504b620ec988922f25f600240aa40fb8692021481783ed02de075c07d9033042209f417a825b107648bc43a815b078e15ac2ba87c7208a1994c1a40fb810a40bc1d980fb207647ec13c82a7206e0fd414b80f705d60d241f6822f02de075c16482db25ca0ad4427884b10a24b744308871105e4b2c1c983bf299a07d214bd04704f20d241f6816f052e368c6cc86ed0de2240c1ca886310a10a5e07b827906920fb40b781d704d60a5c81a91e9072e5254439887510c221441ca89030dbe1b84705429780ca0b2cba78cb7087a32f207dc349010a40bc1f683b3045e075c07d84b3052e0a9c81b83f505d640dc1478c0f12e608bc0328299186e08dc16d92db18ba138435a9048852f021481783ed0766411c232869307ea382207dc085206e0fd41478c1f1b320a9c2329046810b0bbc823856f110240e407d903d052e587c151903111ba41043f693b1207661342328085003605846db8843869240aa2b6c5710ad91fb69d8856f2c3e099c07d903d052e0bbc82382a320622374820903705a6019c81d8401283103ee07d829784f20bbc8238103052e0c36a0e903081f740dc08182ef208e0b4c2b780fb0fda41249d8888120721d9c421961f07d60c32421d04720921d9c175903b099e13cc27384ed208a41043bb903f098e316c0f38477012a292cb47430d8ade0a8c818888120720bac177904705a6040c03380e7137a099c81a94850596084c816830d10860ada3f6c303119903ee2b7888120720bbc823902b01f641143f684f3208640dc557834907d64bc2557c56f00ce040c177904705a6039c1819049206e0b943f69043110240e4430884f10be203443881e306920fac0bb83c72986056c3e390410ad619a432640fb8ade220481c902b03c62abc82482f90f9203ec81b885f06920fac43883c6a3a347448fa40fb8ade220481c82ef208e40dc1a483eb01f6410c978c17725e1301ec268c06955f15bc177904705a6040c0338303279915beb0f82ef02065f6a177c56f207a0bbc55790388adf040c2b79033054e63d48e8c01f010515be081856f2092588c310c01f242515be08180872062587c13c8621207261dc988884f1076218c917903707d60d1c12994c32082474481580fb0ade410a8e8c103010e40c4b0f82790c4240e4c3b9311109e40dc1f594c32082139c41d88bd283e484c00f90d48adf40e40a6817703c60d7c1ca815b0ade47443349044955f53648198aaf2c3d0bbeab49049110240ccb0f82a9206240dc17784eb26ea4102440c103280e020ca0383010206019c13c82a3054e40c482382d31102039c81e965b09d6410446ed4db11b9596ec6b80852081501e18080670032013402790312076501c13c82a7206e411c440903d0802536c8209419b0c641243b39854a80f00741808271280e411c35c86b5207a55a48245407809e40ec02690311102613414b903d08ca3122440c06702060b4c18080e709ce410427a90490eca13b481f86d50eee4ec481d84c72a0211dc7254833a80e056a310c62105dd1cce216903e84731164203903a81f7078c17583eb01f63e3c07992bd02e60a6c81992e910ee214c1e383bf06160c4c3e3839705921d7c8f4903501264bac267873320920c0c362875c81f7078c08187ed27624d8c909808b208a) (ReplayFast.packedGroup 6 0x4bc2062c02f1e420b94a66949f209203ec13b80c52056047408f94d8818b00a41728023293e412401794cd01f609dc3a980e70d6a411c39f87512ad240f4066810b018a560c7c781732b9b57dc0ab90450ad615c432690430cce19940845583810a04148179037208205bc3b7846b16a54dfe4d5815502ba41142b585710c9a410c3338aae818b00a41728023293e412401794cd01f609dc3a980e70d6a411c3a886992ad240f406880c50062006c40b922f111a1fdc1e1846b088e20942258405080241142b5903f2076193c2f985f728da10c21e1d04129f2041481790371f1e05b423998aa81f7527c8249569207a53340858f21068a0cac07d86990d7a1d443a994d93012047c29f902b0c9e4114a4b903f0e2a0f0a07dc32b068a527c8249569207a533406880cd018a0b9408580310036008c014802f1e4209c413c903705ce0bac81a90390e261c541ab83590f3240fc81591d902461014816937f1f1e0214151902f2062613c2b6880f2086224407d8433091a5404820537f82e605549bf922f007a1fdc818807f2a42641a9cac023005204149ca5569a99a00c4a4f90490d8a5142918c15d246226e2a6dc46d14c63e3aa6cc6bd30955336a769032a68f1f64c7f853f0c9d4c263ed878d0e314bc60c39042a5671c5481a52b1844e088c019845909da1c8294cc06100c64a648154c07a05e03a481b806f021205b40eb834506060a6c1f892e910ee63cc5ff8155245e1fdc03f988d25e240c482386b52a412ffe0b681d70216000ca7798eb268d289626b82f925f5230614288c0808f0ba407b81d70422097441b92ad10fe011c82284d52aea4c3444cc0952c6a40d2023c4f50b0652ccc5f93f308ae1acc81f903b07fe011c823483381ee40da237c0f1030601e203ec83f258e22343f88447000e01f216dd0370d320b6c237828f206111be04380d92a420a0c81942db810a40bc55196fd312e1d7c34c8085205e1a8c81f84d331f6019437c90350e2a41243529033054e3172128c621207a021481784e9020a09448218aa30cca148c16d93b3206240dc1478085205e40dc07b877120920bb427093b320621d7c082806500ce11bc81989bd206a1be604982cb256111be81b877120920bb49d99031020a1be216dd04705b613a40828251208619943b9852285b7019c274810505a6039c12890430cca148c042902f1546188481e830305fe1d3481990350c9a52fc35092fd0ad61614c7e902a84a304142748621207a0214817806704a2411c169846f01ce40dc07b82db2c820c0c17f9039206640d40ec83ef297e1a8497e883b262220bc42781fb2d7a19448fa42dba06e411c082903d20921d9c16d91fb283a40c414982d685b7411c81e90490d3a40dc033810505a6039c40089bd054609a481a82db20620b2c6684801aeb60ab2128d037276640c408284e90c4240f4042902f01ee625c12891fb04f20a9c81983f10df24124b2087712072148c0ec98770ca2622c41d46f9810a40bc1f8821101ee019cac8883b262220bc42790c7062640d4c8994f10ca240e40ec81fa84a34ecc818810509d2188481e8085205e019c81d846304a240fc04e80e707e20a3c40090490df20a9c18083f518612006042902f07e240c4b2082ff07ea40d416d982484a3188481e903b08c6625c042902f01ee4ecc818810509d2019c1478251137a0a9c81a82db05962ffa128d03d09b202540328085205e40cc37c90492c8240e40ec825130ed1886400801f0c42411c8f99037312e021481780f7081e40fc04a8407207610440188f212082131c62d84d11066410c32c84750a0a289444c889711222324b1381d703aa177c815902d280616540b296d7252920cec4b8085205e03dca598aa30d661ae482490330ed2018c46483f105064c22310c801081e101c81d8621098e316c82084770daa40dc3b787791c95188640081050c4120062798085205e019cc1084570ad6160c2ca90432056200481986c50d72412482382d3293e20cc82081052566301a419c4d71065527e1769036980f411c033810523f650744de8c069067075c03098fb0cb21d94240982f0a15200627984570b2a40ac2c6856b30421a64042902f00ce3c84a4f9041106663eca6690470d5a1acc916904905ee3e94c8e8801205a40e413c98f701320e94090808330224a5406c9582a99b20cca4f9041010a40bca5f94ed1003608434c84f308ae15ac2ca902b03ae204c81c98fb261a3e9481a8801205920cea4f9041010a40bc27984570b2a40ac0eb856b30421a6406884d72092588c82394bf069620ca409c34f102662b2a5fc287206d527e042902f09e6115c2ca902b03ae15acc10869900ce041490b90492c465904823903905a60d3c073815b05fe205481a92ad2ad9485e042902f2056075c90b9650a883588c823542b8ad6115aa0cc2890fc9503e230942aa80f137c81e84e309b64f3e824903f081e588a9e6d2b500fd4bc623f8473207640f436291fea5b703dc079920ba05e02147c751f58ebe148a863c2e705964b2234dc2ed0d353e9e81d91ff207932f607983eb05d656341df82c9059640d41cb91e8996f117481e4c0f82e63e3a557c16f205d292e14e903692e7138482448dd8c16159a466c181205d220627084e309ba40f4431d045317e40fa412c5750895208627182a7208e))) (q (ReplayFast.packedGroup 6 0xe5c1f490370626213440c9579208a165c9a355ff9e42046c08e811f032240e4aee903f29761a643609569207957763888715209e1e62ab4d44d0052008c46f80e701d2064481c80fb2066046c81680c502161364a89904526f60754817808529f24e743f28f8ea6f7024492495b9068a4deaa89c0630122078492480d3068a20741f383972af152ee014802311be039c0748191207203ec8198063023640b4048811f023a03140188f210f8e1f543ec8799208a0784388903f09b61784069880b117a2254318856b09671a0424984b3080a40f2a26c0fb206650661419036a09f1f541ad96249dd70a247c748df91be20ce41995691f1d20ce0428833205d237e26780fb2066046c81680c511be07840ea9045205e13dc27984e9010a412481e90411f1e1a949ce941891bf133c07d903300c6046c8168091018a006c40492fb10164ab497c88950c5a412446f84ed09ca40f482086a51dd6004c95195909dd7036c47192131f1d237e08d902d0122031426780fb2066018c40588950c5a40fc82484cf01220314031880b112a4bec97c8809117e237c2f0904509e613a481e90410d4a101439b844709fe123246fc4cf0062006c249848f080612a4218903a8c5b133c27a84f709e2587c81e419181f640cc031811b205a024406281df032207bc31684cf09ea13dc278880b207a411481f88952bfd18b60c881ef023640b40ef80fb2066024408f811d018a3c8431686990d821ac481e9047297e3bac81a88df0e2a411481f84df0bc25772775c0c5042a0e6497e8ec7906e4c0415d48df8e261c543a887990f6e5efc775462d8052008c073819103de046c81680fb2066047c08e803110a218b4763903e8c5b00c40c8862d100e40f40f7811b205a024406281df01f640cc031811d023e00a401180e710a2202c44a840500c63c8424985df1dd61e6438988de9dd71f4c2cb864e8c5b06440f7811b205a024406281df01f640cc0318031023a047c014802301ce214440588950c5a20740858f21208a3bac81f85e12af20e6481a87130f32124c202903d0b3212ca775d02d1d8f018c38a88dfafee40d2428cf2110a2411426f84db207a40fc2598711209d21467908807207a134c820885109b240fa428c8df0a321c443a087990b2e1932403c595096518b60c881ef023640b40ef80fb2066018c048811f023a03140188f2101a6201c822862d09a6134481e903f0b2a1b04afd462d8062047408f8191023640b40ef8091018a03ec819806303de034c0148023099e039c403904510a220ec790904129f2041481790371f1e0fbc14283130ebe18b481e84d9207e237c34c92fd2565237e3ae87110fa61e62316cf210c59201e79084df207a18b6360945083df008c01480e931f6039c27590408323046c81681df01f640cc062810b004600a4824880701d263ec073904109ce13a481e90450d4a1f240c888df29750646c7d904109d24114272903f0bc2031c40e88bd032218b40d3865103de48dc8174807a092046c81681df01f640cc0318091018a3b1c775880901a64bec95688bd25f251342b59513207a1a942268013100d544e2b5811b205a077c01885950b12411482187c92a265164820544d823640b404880c503be03ec81980631dd6202445f8031289a4114b1386a508b640f2b13c7c9018a52eaa26c0fb2066046c816809103be3bac018944d207a1a94b1092a3ae2a40da775c11d0236138c27084dd208a40f481f924b2bf53b1e76387b70f72059a763c11f023a3c8453bc6810f31110e08e811b0062138c26b84e1208a410481e924b23dd03ee08f811d1e4203ec1ae87990d0229dc81e80fb06ae40e40af835d023640b408f80230052110c07498fb01ce410427284eb09d240fc3009049208a1f8c2f087c91dd63b1a221c02f04e229dc81e8065023640b407d83572072077c08e811f1e420d743cc834501220314b13904908864104269880910ee4a8c1f59036a5474ed438990348887046c81680fb068a0d5c81c8a77207a00bc1389627209209e403281df02be024406280230052618c275902f01ce0fb4082987d1f1e060459e8b37088610fc951562784f201940ef8091018a008c014802f09c22024405887710a622545c1962701ce53e4817903725920fb4a4a82c9276a0e5c1639034ac4f410427084e509d2587e81f90452bff10142f0849297070a649708f8e94ef046c81680fb06ae40e40ef811d023e3c841ae879902be0d1404880c500621afc25995fb08be412481f84cf09ce13cc82090450c021f8cc7d85e10f9229dc5c1880910ee3bb41c783c681f7047c08e802f1e4209dc07d903d25e31afc363879881f73c8408f811d005e09dca6c904904de046c81680c525e2560c7c7956901f6078482284e925c24102ab4c0f3206d03ee79094d92b063e3c82484e100ca09e434c809101f655a2ac1d04909c2019413c8091010a0a9c8179037208e07541f880f71012214c34d52f19e42047c08e802f04ee5364824826f004600a407392f11f1e0a640829040a5e300a401180e701d23c8408f811d005e09dca6c904909c2019413782790d32046c8168091018a03ec97895698fd24b34239803d299b411c1529030a5e300a401180e703aa40bc97094f881f73c84a6c904909c21a6404881670f6e1e64357904708e61fa40f090450b0a) (q (ReplayFast.packedGroup 6 0xc422c869908ae14ec91980c3018a410c2cf94ff056e48bc3fb98a720661ae48238487315515de0188457018640ac2bb90450b06410c2f08f8f0b3240da2f0c0850c4205c481745998062115c2bb90450b06410c06180c5056e205491794ff255a120c3fb8573079240ca2bbd8fb0062116434c84570a7615ac061902b018a042c79081e509aa4c2c04895af205a40cc09092f08ae74b6cc3998ab207612ce52a9046878b0f1403d43c9850a23041e2c00504b50ade061902b021615ac2c194ff02b1047e08f90368323030c421411f818640ac0f1809300c203140858031023e40b415b903f078a40cc1a784b3032221cc97d83bf0792525426884db07d21f1c8179041208a50d40cb91f88967133c27984f52a4641142599048878b047c81681230242030c81581e300c200bc79092f1078a039426784f309ea09dca91904520920d14259c87726d10f16790811f205a048409192f127490ade08f902d024604840188f2109da0adc81983b1a5e2116215bc4ed018640ac0f180c5021600c410a834f0322211415d4191a5ba4c440ae93db2ad9047e061902b03c60ecc15a8061021600c40c4811f03260c2415b9033042a5ef495f828728820642184c4f309da41142f0903e856f024c06280c32056078c03082b503120adc069922f2a4622fc018802f061241241d886990d72503482343b1818640ac0f180c5021600c422f856b06924c2a184c3030d8a047215bc0c3006200bc267819129e61b141958c4708bd0646267904909c61374822903f13821c6c3ca924a823f030c81581e3056a024c03080c50062206c40e92dd01a6133c07d9033023e116418198c6823f133c061902b021600c40118029005e039c08e86c52092135c82094f9272a40bc22b95fd1f1d047613b845f068a15acabb40fb903e21dc423881b262208541a782b704b60c249da40c381f6030c8249037060640cc141830520720bfc81a943901f6030c82483032066046c816830520720bfc81a8399042a031476340c3a06e03ec072811f023a00c40178f21032240cc061903d07624bc422f815f04e50ec6061903d032240cc07d80e5006209a422c40c3832240cc2598f8f0536017c08d902d01f60c0481c82fb206a0e6496d80c301220314270880910a60ec41f592db29ce1a6ca6643b18216046c81680fb032240cc180903905f640d41cc80c325b6024406284b31f1e017c27080d3103a064c2ef8875023a0a6c1d883eb078a4a9461687c70f9241041fa91f9208912ce08d902d01f60644819830120720bec81a8399023a0ec406c801b287640e4042902f07de4b6ca73903105460fd4616419181f6036400d8191047309e4142857283234b6c06180fb01ca046c8168091018a00c40c8904509c608e47c78443207a508496d930d206a0bf4b10903888874b6c352901b20625c0c1add75b208108e60618063023640b404880c525f64be440492ad047240f435295912492004c1a2844d0ad6059a11cc0c3023640b404880c501f6039408f811d00623c840d7922d283e411c2c481df890e410a0d7d2d914c21a6401f8238832300c40c884d709c24104318903c8323018c96d80c301f6046c8168091023e0474062803110124ab40c890390186046c816809101f6039401893f7207a1a94b10419181ca036417e9035042a56440c8903c818703ec07280d9023640b408f811d018a00c401180290186033c0f081d503be411481790392442021418090491f1e40dc8198285032240f4979968108e2119cc789041208640ecaf38585260a12dca5281ae83233c842bb8595208e48ac22f40fb823640b401888df032240f407d81e127ee411207dc0290046237c0738443205e53e41ad9049206e1da426b80e901f640cc08d902d01221664ad8444386b6412422184b28c6316548f74599832240f446f8031284112ce08d902d03aa237c0c8903d0062508407d903300c6046c8168091018a00a401188df01ce03a440488bf032240f4259903f06b64124a26811f023a00c4790930d206a1c5c39b8799221a166482386b708bd06461ad9049289a00a401188df01ce03a40c8903901f640cc031811b205a0244062810b0d4a1384428902f03aa034c404937b249252ac95b881d117e41141a28013089a1cf431587c731be064a259c35b20925134014802311be039c07480fb2066018c08d902d0122031426e84b30f8e18c481e86a510a240bc0ea8809117e1cf2428c0e9010a53e49ce92f31f1d18c646f803108ae12cc3e3835b20921374014802311be039c07480fb2066018c08d902d01220474062856b249641140f085e101a622f431844b386b6412426e80290046237c07380e9032240e407d903300c6046c8168091023a031408584b3207a21440af924b07ce41141cb81e1258255e2428c4b3207a0d6c82484dd09125134014802311be039c0748191207203ec819811b205a047c062810b0062117c34c95132afe4112259c35b209203ec81986a52ad10d6ea2680290046237c07380e9032240e407d903300c6046c8168091023e047406280311e4252ecaee903f2bfe0d6c42887990e26271481a834502be08549c5883726224c0444892fb05760634259435ba976237caff875d0ebe3c8408d811d023e064481c95dd207e5134014802301ce03a481680c502160d6c82783e707ca) (ReplayFast.packedGroup 6 0x40cc061902b069e0bba1e1c18f2092030c81581dd0122047c81e8061018a133c27884f709d6202c81f904520822234202857529b6111216dc0c320560574819834b05b50ed61f3832d2c490b6e81b80fb02ba40cc08f903d018640ac011802905b6133c2698aa701ce53e47c788e5205d0b6e81b82ef20724b6c0c7904902ba40cc061902b03ba02440c4811f207a0184062810b004600a4404930b255a15ac2ba8571208a410c27b922127fe1f64a5c951d268e410408490350ef20b6cab642ef81f64b6c0c7904902ba40cc061902b03ba024408f903d00c20314011802905de200c40488f9076a224443b856b0aea15c481a9045208618b40738715207e101424985df2f96191c3e38667078e0fbc81742ef823e40f4061902b004600a426784d301ce410408294f91f1e1fac81740fba5b6063c824815d2066030c0c491772056077408f903d018a042c072830505fe40e481a834f073203ec1da819309be134c2ef904520821d6432793190a764c4a0c7c15d2066030c81581dd0122047c81e80c50d4a13840c7903725b6110c1e18f8f069e0bbc81c418f823e40f40ae90330d4a030c81585770696063a2bbc0c320560574819834b0787047c81e84e1018640ac0ee80c50122057481986a503df4a8c924418f823e40f4061902b0216008c01480e931f6039c82084e909ca4114a4b903e82bb20cc0c4815d031e030c81581ef05f60c0481a9039206e0d241da41ef83de412404880c3205607740628061031205740c780d3245e047c81e810b005e09dc138834506562e0c98589ab024a41042b58571208a14fc82184e9077f199432341ef8122030c81581dd018a01840c4815d031e034c9179177023e40f4085802f060609dc1a2832b1356411427b937f0fb20d8a0c7c11f207a030c8158023005200bc26784e109be134c824904520820c0cc31827701ce0cac08281251f1e14fc29d8c072f9505760c4811f207a030c0118029005e063c1808833206e057413783450656049429f853b03be133c27084df01ce412482287d92f95077e061902b03ba0244062810b25aa4bac0b7920a82bb40dc0c48833018640ac0ee8091023e40f403080c503be41240ae958309c20a947c788c920621fc40b9988c83bf077c820818f060220cc061902b03ba024408f903d00c20314085802300521ad42759863208e039c81783c3020a1fc47c7880d119205b426f95cd0fb241120efc26b04f240dc0c788330d32030c81581dd0122047c81e8061018a134c5c1880910164124429888d0d6a411c235876f104a0c4c82283e92795063e4199037018640ac34c903903be411c35a90490322018408f903d09c207740628091101221dc464882b02164c2c2b581ef0ae2410c2ba9045117e00bc1da9035031e0e5c16382c91fc61cf408f903d09c2030c81581dd0122018406287c7076e4b4c3b4864d0cca41020c7c11f207a030c815809103ba042c062930b0ae2410c2ba904500c2202443b88031032523c1df818f205e0fa40d3939e876b047c81e80c3205602440ee810b018a4c2c2b890430aea4114030880910ee200c40c943307324ed40d3948f07d24e7c81741ef83ba0beca9c9035206e4104ac294a083bf40e40c4811f207a030c815802300521b540ae830303de077c26784d301ce4104a7c83c3020a40bc3f88f8f101a4d4c0b683450d25077e061811f03121b540ae830303de1a6481581dd012240f403080c50216008c0148809101623240698877111a1fc491781911356411427b80e7078611ac2238405207e077c3e3937e83bf5284959415da2ee428c36487930249047e061902b00c2077c7908577108640cc0ae902d03ba0314048811f101222fc35c90470d8a412434c910d0e6d047e08f8577108640cc1348023005203a4c7d80e709ce41020aec12102464bc208fc15d018640ac08f82b685df0bf481b903525b60a14986411f85de3e3c0ef857702ba0d14061902b00c200bc36286b92cfa09bc8249047206e40d4180876725b60a7c81c81e3023e548c1da88532d790bbe0ae80c320561fb4061902b010a40bc0eb81df0aee05741a28061018a207413c881f272a4104c7d884320661b14151904902de40c481b82ef07e2188437c92a5206a02444ef902c9087030c815834b02b9207e34c80d904d20bf481b9033206a4b6cc8c481d82ba0d14061902b003600bc04180d904de0ada0efc15d018640ac40e87ed03be3e3c2678577004600a440f80e729e20c14c63481f820a188482084d5208920760ef8f8f010a40bc061816f2055077e061902b103a05cc0ef481d8aee2074823829f206d207635c9033050a40da0efc81d018e033c26785770d32030c81580c5021600c403f84570ad6055c91795a120661b1435c9049208e22040ef481d8062133c08580cf018640ac3f8880d2856055a40dd03929e240d22bbc0310aee1162318c75f0ed24ffc8244507807e63ec5df8507207e12a4ab74599874e40d22bbc15d068a030c815802f01ca09dc15bc34b206505760ae84f3208a030c81584cf03ca139c82098fb02160314276903f012a4b5406d801b2426303a0aec01b0aee410499890370062115c29d856b08b2030c815810b056e160c82281e502ba48bc0b992db0d32030c81580c51e42629c81992f10d8a0484824902d09c63e9215bd03725b6)))) (q (q (ReplayFast.packedGroup 6 0x5608f903d018640ac2b5807920660184062810b069e034c82482ef25f6200c96a87f5262201d4350843f0882411c00a9633078a5c04818401580f240cc061902b00c2042c00d827904aa0054038862c80eb030c81580c502164b5403092fb26224be403c9033023e40f49248261297e004c1089047088e40c403a970081a7034c03c9033023e40f406286a503de047c81e807920661a94398818f208a03ec81680230052024c04a808d206a40fc27785f701ce5f2c38b96a681a701e4819818f208a03ec816811f207a03940698093012a40d481f82ff0bee412432787170d4a5a9c04640d3a06e036403c9033018640ac03080c500364bec98880d320920bfc81a82392715034e08f903d018a1a94b8a825e80f3063c822811f207a030c8158061018a01e407282fb060240d481c90370126078c96d880b112a0b6c1e1902f01a615ac2b886470cce410a069c3c3205e02147c780d30d32030c815806100f240dc96d80c505f640d404983012072078c97d92f901f640b40918121023e40f4790991f08961edc2398546878701e40698269031e411417d90350126031481b92db018640ac03083012072078c405889505b62324415880910ee4bec96e80e50216006c1f783c311ce18b60448f8e81a7063c822807905f640d404980c5206e4b6c061902b00c20c0481c81e31016225416d88c91056202443b80e50216034c81783ef076a0f0e0f1856b0c8e193c32887c703f6054c1e342db81f640b408f903d0bbe17dc480903e81a701e417d90350126031481b92db018640ac03083012072078c405889501ca063c82280fb205a047c81e80d30ad615c482186670886191c0acd03f0bbe2402069c0851f1e01e481b92db018640ac180903903c60bec81a80930606412407280d9031e411407d902d023e40f4062810b005e4c2c91c834529fe09cc9d0866725c2065c820947f23f101e60c7904501f640b40918121018640ac062810b004600a40178f21032201e4069904929b20bbc27b827701ce0d1498581d703c640bc81c87d912f65f2c326819b04060f8a069c07905b6063c8228191023e40f4061902b021600bc1e18f8f08da034c34c844b1112223491787fb0c5a09bc1a2817302b118b608f903d08da030c81582790aef05cc03f40d387863e3c08f903d005e1cf203cc2db031e411407d902d023e40f4061902b018a00bc2b58571208601e40a880d320920f0c7c7816d205e199c221903f246a2e0c34c827081a7030c815807902a2054c0c79045032203ec81681230242047c81e8061018a042c0178f2129b20bbc27b827701a648bc9bf87d90f6a0d8a03cc2db031e41140c880fb205a048c09080c320560314085802f1e4201e47c78085205e075c1e1904929b20bbc13b834525a90f0e07d902d0246047c81e80310036008c014802f1e420a6413782710c5a604203cc11f207a030c8158571208615ac16d818f208a064407d902d018a042c01780790786075c0f1902f2072199c245857701b61be4324819727411be6824818f208a0b6c07d902d0246048408f903d005e3c843eb87990df21cf697082708df3412408f903d05b618b635781b68aef15ac08f903d018640ac2b890430916412407d902d024604840178f212a3a40dc97087d711a609c42a3c7990d5e411a245c4f70fb25472221c4ef0a8d01e608f903d08da063c82280fb205a00c404a8001207e01e427785f7094e1fec32384a9113e194428243c380c24b544058805068a223400382770d32238a16dc18f208a064407d902d023e40f4061902b00c203140858031004600a40179041293213a481780e703ae04147c7816d05b615ac2b890430cca191c2ef85f7207e02542028803100a224401f803d091640ec81884a92cc90b6e0c7904501f640b408f903d018640ac062810b2472221c04a8467207e40ec2fb91f08323008c01480e931f6039c2749040831f20cc07d902d0c32064416d8345005e063c819830104ee3c84091812129b20bc481a809320921a6413780c32056079408f903d0aea0184062810b004648e44058b83111a4104478903f02de29e481742f1aac252b216dc18f2066064418080c32056079408f903d0aea03ec816812302420314085802f1e4226ac40b888d10664c2c0498095001a40d481f844d0d3209dc38b83590f3106464199039023e40f408580c3205606444d58817111a4b740c7903303ca15d407d902d02420184062802f26160bc40069035089a0bec34c82ef04ee41241b1894f0f6a1f24537418fa06e030c81581e5023e40f42ba80c502164b6c0c78f8f010a40bc16d904905de0ed60b7923885df024c44c42dba5b6030c81581e5023e40f42ba80c503bf1a94b8a815c831f4b6c061902b018a079495e415da956569c22640fb823e40f4061902b00c2031404881dd02ba40cc81b82db25b61a6407d90450aea137c405888d089a004c20092b7207609e4142958f1f1d03ee1779039005240dc07d802325b60f0c073818f2092057481980c30312047c81e902b0062006c3ec81df09b2134c553903f29f23e3c81788e5068a1c541da41df831e412417790390fb200a481b80fb00464b6c1e180e7018640ac0ee809103120184062810b0062006c401881903be0d141f38397065a064c09285df0a765f2a0efd03725b6077a177d03702ba) (q (ReplayFast.packedGroup 6 0x11c406c90472a4240c438b87f910a61fc443e8871262a082c82084d300de03a406d873d0ae240e481b82eb05220f041f593708e7b11c406c90472a4240c438b87f1262a26e481f903720621c54c6a4717807a03a403d8291206d15c600a856b0ae240ac1ab81648df30a1417492db002a1fd4988807f07920bcca7f4693880e4b6cc67850b208e1da4b1190488ccb13e414282e925b6017c34c953721de40fc464952709ae18b682386b32091151e81d803f09060a143188bbf0e6512f681581e3270111be3f8887d09a247f4c81444188261c621ddc47108fa3e9a1dad1ff20750b6e90b9032859f00f417692db25e601ec81987f100d64c5417682b925e640d44de903284c31acc382420ba06e411c3b884eb09f2082c06a80d701b253e4082902f1f1e098481982db05de40ac1679035076a0eec0ed81d9208a40e42c294b887770ba414d83f125b60eec81d803f2c3a0f0e9a887f887770ba40c092db068a4d64818821d0536017c1f8801500b6307401a903f080e025481e84d92ee24a9c4048699059221dc3ae98f3058d0ed681b902f1f1e40cc177902b002a0582167d03709f2411c10594f9205e04147c784eb0ee2098481982ef2056005416782f3868a0582167d03705d20a6c1f892db27164c4442782cf06150bbe1a588e485b713ac3b8820b09f253e40828f8f04c240cc81b829b205e0fc400a904305b640d4177938b13c60d149e042db89f2082ca7c8105208613ac3b88f8f04c240cc81b829b0e0a1a64359903d08e23fb426c963484c340dc14d902f03020fc406c92db0d6a54843ae9031311a5f143f891d510e20d14c888c07197a643a105d0370ee213ac105904305e60b6c073809b206a098481986b50e090b6e821806700d201b47c794ff207a11c449942618506410c96d877104c24b1c17787f107e240bc04282da84c3098497e42ef85060ba496d82ee85e74b6c172830505fe0c0c81c903520660d1c1f5828327160bbe98892c7109e1fc418582cb20624ecc16dcf8f030e01fc23e8471207640f411cc4072c45082e3b884eb0a4640dc3328671208a40bca0381db07e208e4819820b04c31a643824255a9d63e3a11cd03725b601ac18186b52ace26f415282792f89082e1f892db00c60ba41419919309240d490c8f8e83df1f140c8c51f0c1a148a0c7c015024715ac0b1411f87d61a6a085c2e328ed034e26e92c3137215ac032809501a640da07dd2952059034e00a92db1192078c063c1632055031623994e480f301ac4de90350ff2214c3f8888f00be0b4c0738303060240dc824903925b60a7c3b384dd29521a6c1dd82f280eb3e3c06380cf01a201e403a80c3802a00ac00c802d013a0b4c81f904709b240f4359958a80f301ac9344075a05e3e3c81b807102da031c06784cf01ce01e4819807520720fbc0628345180e030c3288665295e4cfc0fd90430eba000c41686c50d6a1fd481e989908dd030e1a2902f07de3e3c03880cf099e3c84326864b018615ac3dd85df0a6e53bc8168ba3101e205440c887710a6064c9da8397206a627c164829b25c903167c7816d0d25030e267864d018a192a03ad02f1f1e01e481984cf00e21f64061864d2c9201d4062d61b207e136481e8583208617ac5b44075899e1f64326856b00e205b4063801529de40b403a839711ce0f9c917835106b21fdc14d8fd4818740bc7c7816d029a133c332850d295e410c9ff86c50d861ad481e989909b215c45a4903f12ba168203cc0c7019e034495e40758fb2033c267864d2c9215ac2ef934d11cd01c6181830520661fac81c40159e4200a40118031018640ac08f903d01f640b40908123002a133c27084df09b2134c8249045207e41042fb84a70e221e643e991f92c3640bc332850d20860c0c1828171206640dc81c82510fd63e3a00ac0c32056031408580230052063c822801500e201d482482ef09ee039c03c904129f2041481790371f1e05b4b01407980e2063c822807520920bbc0c88015018640ac062810b00f240bc0eb83b480f3034c038807520920bbc0c790450322005403c9033023e40f4061902b00c20314042939d1f1e40dc9f581ef1116223495687fb0792053c03f41ef823e40f49ce80752092063c822801509ee03ec81680311372111481f84010bee129c81d84bd14d9034e03c903304f2034c81780851dd5034e038818f208a064400a811f207a030c815801b291218b203ad037023e40f403c90330d4a063c822807103220054061902b018a008c014971502ba075c817808529323e3cb40904080e3005403c9033023e40f4061902b018a01c4419807520921a94c8e903905fa40dc81a971532364bf4820883f111a546c87f903f23e240ea03ac01500f240cc061902b018a042c18282ff207240d40f1834f272501c600a80792066063c82280fb205a030c81580c5021617dc81f8095106601c482483052072078c9be407181f640b40c790450bee40fc2ef801500f240cc08f903d0d4a547a00ac833023e40f4061902b0ae2410c2b580792066063c82280fb205a03140118029002a075c0f1902f207202142458f8f209201c4a4c9041273a0a2497940718cce0364072951d0c8e0f540cb820a802b030c815807920660d2c00a9039023e40f4061902b0ae2410c2b5818f208a031408580d320920bbc2458aaf25a9) (ReplayFast.packedGroup 6 0x581c2fb948d0c8d09d6042902f051e40ac14b904131f640dcc4b84d303ae018497d92f904ea2b243df9247206609ec8184275852e4104230958f2075063e042902f051e40ac14b904131f640dcc4b84d303ae57540c78a012c064b7c2308011068a40ec2268a530d32036413a82b6831f0a5c8208085205e022c82486a3078a40fa045d03705b640f414b9041011640ccb8a818e85b70a5c82084d7206e625cc7d8085205e0a3c81581d700c205bc1f88621208a195c40288311056214c46494c3012600241419035267e40cc1a2967c852f40dc36a820b20920a3c8158085205e04140b78251208a138c9d9903103ae018403392db312e160416d82a720660d2cb258297262240e4c1c92fa85b71b541059049051e40ac042902f020a05bc041801f23de63d416d4581b12e4b6c36a820b20920a3c8158085205e05bc128904509c6075c81e91f30aea007402795d5207643fc2009033089a0a9c34c876b068a09ca147c6d50fa615ac2c090412766082c8189049051e410c2c49689270e40f481b82a7207661a4819428f8daa1604820820b20921f4c0828597208a138c3f593b3206215ac042902f00ce061432a880f09ce40dc1478805106220ac42988bb218e18bc81a87c929e240e2407c085205e1f4c2c090410b2e411432a81850daa082c82484e30fd615ac81e91f3009e40ecaca8889105e40dc402d2db31d9165e042902f04a216142cb47eb810a40bc0ed9045154609442cbc185208516063e98085205e0054790858103b607640ea9045207240b42ca8597207a1a8c81f84ef136e17dc2539295074a55ca3e9c01502c5160681b87f7312e02148178581207a0fc42c5d02f31f613e400a81630b12165482190450cf2061426a894712864aea2c0c085205e1a8c81f80150fa640ec033804f183a134c03298fb1e420fc43f584692086491cac78163206209e42c585812e9e08a481a47eb810a40bc351903f0fa640ec204804f013a134c03287f7312e019cc7d80151e421fac00694811192412444b84f10a0a12a40b181610e2260dc25347f7810a40bc00a86570cb25a6c82247eb810a40bc1f886a3207e00543e9903b009e10242698065312e1fac97c812308891faec7d8015105a226c97d81fb0a0a28c40c284a902c64e0c82147d389a60194c4b8085205e63ec00a84610802491c0b18161206215ac1a2844511164be495692fb07e2592c4ff987d20650f1604992b28533134c23093d481170a64269808b01121efc81b80d9003a222c176876904e222fc34c8736831f40f4042902f078a40ccb8186a52062564c988884f031d0f1614c83c5109e4be43dfc4d30116563c04480d920760074230840104e21a6422343c5810a0f1239ec085205e134c27884f7207e41143518a630cae633c8234087a07a40cc043903104221cf482496812b223e3c9888085109e0f16817818f87e2530a043c2e900ca63ec26780db002a5c0c82484f109ee40fc8228095080a536c0c795b91012232497d86a1255a1fc497c9047088a57d41a283c5010e3e3a0c7c01503b60794817902b010a063c7c789b91116223495687fb05e60f1239ec2e909e240fc27b904529b60254c7d84cf01ca4dd47c7803d186a298436fc1db205d188e82484f1207e13dc822809500ca63ec267821b044640c481a82e70ae6202442382b88ae7117cc66446fa06e1dbc27c86d525b613d43bb846f0436088c818903505264c0a237c4ed207e0254279904509ea41243b784cf25b6005413b827104f2117c1cc8f8f010a40bc41083f120564a94c3e8a16873312141cc445f83ca079cc87439980be025417684cf2d1e2984a808037080e489a08ed4b32086120c279805f1e4240dc1cc845f0ad6165482a902b29fe15cc3f887fb0fea203444f846f04f2188c13b811d068a40b40ad80cf03c640e438b8631208e141c52a903a8c4763ec18082fb060640e481a904903c6024c512446f84e609c41a2830102b6078c81c4399a966410c24198fb00660ffc203840f207640fc268839904f25504824876914e50e66203903b007e103c81f94b32086120c27998fb08de01ea0fac2b5030201bc13c873c83970e5ca4a406fa06a07a481b806f20720fbc31181cb206e01bc81c83ef030264440f4834525b600541fa873d04d6099c5948b3d073240b40ce81a703ea20b4418886110a61b7c1ca4623a07240d404c902d2e2e0e641fa89ec80df0b9c049818132220d1496d801506020d5c1ac835100de40ac97583f10c463f5448e826b12a1188e26783450fe21fdc406882f02aa056c0fd8bff0ad6194431183d90c9a41123acc26b206e0fc414d818132220d1496d801501361d643df903906ae0d641a8902b1faa2cf43f883cb101a2ffc0aa47bf84d640dc3ac83f1030207a41d983f516791d6604d826304ce09ac1f8829b03020d1496d806f20720bac0e582c705924b24ac6884f20621fd4430952100fe0e54372904683970604c88834525b600541cb8327292a21cc43b87f525d23f541ae902a80df0fc414d8181322207a41a292db00de00541ab835906a240ac974885310ca0e5436f903503963f543f887f7101a20bc96590572c1240b236fc69907e24b6cb5e90c70dbe40c4a9090468e7b40dc1f8829b03d20ecc1fa8ac68e2f061c3df8b54878311c406c90472a4240c438b87f12586))) (q (ReplayFast.packedGroup 6 0x11620d2d905205504460309047011a412481b8063020a41043b792db05a6019c00a86990d8a40cc17482870222213c42a9311113e097410782112062013401a8171880e103c81d903f08ee2992088c08d209240dc03090470d8a40cc14382e900c60414820876f0195018e0469049206e13d40238061208e0b4c042902f00ce039c172830305fe0c14819903520720a1c10a80630d320974988884f2b920c32031c085205e023482483052072076417f9035012640dc0309047060640cc143806305ca4b6c023811120821dbc481884f10964c44464938b09a213541a7903f208a40ac2078806811b011c0309047011a1a6434f869d206640f40d290312bae03640b841a580c2411c046869d207a1a7c8198699008e069406c822504e106960309047008e023434c869d207a1a7c0b89032831f0b2c18741718106538c54a4111820a4742046c11120820184823808d207a011c0acd1fb2076119402391fb020a0184823941d206261345d04111811a40f403081b6811b40dc04684ed207e0254042902f09e641140ed84e72082195c03090470eca63ec26780db0e62011c17687770222261c2848a532a01044606d804700c2411c149830c811b01848238a4b206e011c0469033299202148178111208a056481c81d907de063c82084d702e1063e023968882e3018482387670e62011c82087771312261c952415980c2411c3b38731008e0b4c042902f0602204413790410eee644494c84d702b1044603090470ece0b4ca4f8731008e0214817806709c6076c08890390602039c1378105253241043bb815993120fc4952411189c61f24481873b111e212a046c08d208a138c0309047010a40bca139036811b0184823949f010a40bc04680cf03b2075481c902d221a0692046c061208e527c81b92db0ece032c0318061208e0b4c0338015109e212c98894a904ba564c81f820f2062103c0268034808f40dc0239041020a4d8c0309047022241243b382d300ce011c8208105011a139c07392db04f240c40ac9033137a4c0c81a415980c2411c3b382e525b60214817869f0422097491e93110596213c81a890305fa40e2088c061208e0b4c03380472082041404684e701ce0c0c08882ac81f3072c0ce408d808e410408292db04f2018482382d3010a40bc0338015207a03e40468159209213ac073830305fe0c1481990352072024c10a92fd07de0764acd883b09b2137c417903f208a07e40d39607107240b20acd03d008e410413c8061208e1d9c088938705ad0446023835a811b011c820903d01f24b6c13c8061208e02148178651011a07cc9c3903b08ca100408890490d36220ca72411180c2411c042902f03e6194407c810525b60b4c03384eb01ce0b9418182ff206640d497e9311109e47d418940f9820a018482382d300ce1a8434e903320920c0c98d408da07a03e481580472082041413c8061208e0b4c03381590222024c04a808d206a40fc27280e7137a0bfc366415989be09448224111810a40bc088903907de0bac032810525b6018482398c51096032c34d875f2e8e4122088c065020a4b6c030904705a60214817806730724eb4824869d0ece0bb427080cb109a212c448888f11921cec0ed81d50f8e411481691f72c36056207cd2db010a40bc1f8811120720fd41a48171054640c407c856d208505c681c8349010a40bc0eb814d04f20184823903306be1a844e89621102610ec6cc4111808e4104030880100ce0414c1c827900c2411c1698085205e0c0440880e7208a13ac4109048808f09e4042902f008e40cc1f881112056075c0b7818f02e240f20c7c061208e1dbc96d8085205e063c0fd882d10624b7442996bd12060c5434d903520720b24824822323c251dcc27902c831f021481786570c4241120b8c085205e0444815816f07e20184823846b07fa2cc2088c085205e011c81983f100c2411c3b78279002a1fdc0b0991106ae40e417589030b16215481e889f09a60442023c061208e1dbc13c8085205e0054174804720561fdc045903d0196215444f95972086120448290450b2a058a065d2db010a4e5a045c2e909a611ac35098cf11364be49889414808f0ba496d827900c2411c042902f03ae011c81e84d308d65982023c08b010a40bc0eb82e900c60184823876f25b609e402380cb20864d8426884d510c5032e0238085205e075c174806300c2411c3b792db090248242f09044808f021481781d705d2018c96d8061208e0254065800b207e103c2768047208612040b898cf113660bc988856b27b20972023c095207e13b42078091205a024c81a80cb010a40bc0eb82e925b6018482382d300ce005479098bf244a10b4919856b0afe1a64c3895af323a40c41a29039008e0bc2045c085205e075c03090470ca2195c32c90452086022c04a8091019640fc81684ef0bee191c2b585832bde40f2045c085205e195c82281d705d2018c03090470ede4b6c13c816f07e21884189903d2776212a030c085205e0a3c815806103ae0a5c82098fb011609e415382a9206e40cc818816f312e0fc41a5964b10764c44956922f105e213c0aa88050626002427d88088117022c824818f207a588c00f8088831f0214817828f205605bc0459049052e4104042902f0d4640fc278828f205600540c7856b0aea411413a8091205a) (q (ReplayFast.packedGroup 6 0x312c34e903c818b011c7c7829f060240e4181904925b609a4216903d023e11cc429945680f3086c81b80471f1e018c17d830305ca039406e806b002a40fc03c94932076016c01a840d0e41022e03182fb206a024c1809039060641241729037008e3e3c790808b207a1ae499e9459085a104c81f84dd018a0a94b2a83451dae0d5481581e325d5031681a92db008e3e3c818829107d62102045c063060240e417d903725b6022c13c82a507d65f12045c06305f640d4181904901a6031427083012072039481b92db008e3e3c02f808b03ea40c4be28311059e0fbc3af8171205d07d610d805b30f65952069c06306064124180903905f640d4172903725b6011c7c7903b007e119c0fd81f5207e034c3f8829b00f507ee96d80471f1e09e4152807b20621fe41f582cb312907d60238f8f2076119c062806305f640d481b81f52caa645481841f5808e3e3c81d8467007e018c181904909c20bec81a8093060240e4172903703ea40bc14d92db008e3e3c530845f07d655ec8228c312cae47e2062c0630606412427082fb01ca40dc96d80471f1e1a6435780c5207e07e481d803f0802119c045949c83f35d640db40c589121c82045c04705363e3a031c06b206e011c7c7806320824b8c81f80c5207a0a6c04540c580c6410403584e701ce00b416990470d725162045c063208201ac244808b208a13a44de80e705a6082c38e408b80c6410481b80471f1e0054045847308e2411c105904320920314176840509b2025496d80471f1e017c00a92fb10124be443b81f911e2113481595f506ae0d1481c83eb269d07e617692db012a011c7c7805f10162254a54884b0fe21a64a909031311a23340eac2ed0ce24c141f483130ebe146c254848c8117136404a8063208201ac81b92db008e3e3c04590470416412417685730fd2298434c803d2a4240c2062c45f03ca4f02045c405206e4b6c0238f8f05a6039c27590490d3a1d9ca2b80c510a6235c446869b0e021fecaf9406380d640dc96d80471f1e017c031904705a60a7c3b7848501ce133c045846f207a234c824862309ee13c413b9045207e0d1422f809503aa40ac1ab9875207107562ba92311372000c44687fb02b1022e0238f8f208e121481b876f053e13e496d8015011640f436284f309da11548248777208a40fc626826b04ca05940ea8398811740dc46987532091018e81b80471f1e018c81e808b0d321ad482492e105da1da4065829b031f4b6c0238f8f02b200dc003803d11c640c4445821b10a6092c164830e81971da426980471f1e11b496d87f10ff64b0c44f86268117018c81e9037008e3e3ca909031007a0a440ac87f910a6639c04582710c46559a045c063207a40dca909031008e3e3c148803d02b21fe442998e720924b6c17a875f019640d404591d481970b9c0c7408b80d6011c7c789bd0eb230d48174063a06e4b6c0238f8f002a1ae4ac4811d2062411401e829109aa018c82492b105da1da413b808b068a117c821842d207e025497580ca80c71ae427a806283ab079481541cb807e11e45df41b7896e147a0b8c0471f1e11c429186712085056623680f4822313e423c8c5b080603d43f8887d0919032eacb902a811b642c817408b8906194ca2480f4810b137423c840327f629ca031c06d01ce00b422c4061a51e09c2027c4730fc9011e81b8063207a011c0309047009e0564820404f809e032c34c8063207a02348248061208e0b4c03384d308d61dbc0b8830301ce13c439e903f113610147ef404f80c2411c81b829d01960234824808b20661b0c35e8061208e40dc08290410ede018c81e846b09a61a64042902f1e42013c81587f7319e226c44e92f910a6112c481856b321a40e2027c08b206601848239037020a4104031903d08d6134c07480cb0d320194042902f00ce00540eb8111319e226c44b92f9088e0a6400684052076232481f804f0ade3072088c0cb011a412404590330d7a0414820903701d2036c34c8063207a011c0309047010a40bc79086510cae411408882e705d640d481c967d0fb259241a8955b0c9904460eb846b09a6019408892c31192003422341118ede4d7a045c063207a01848238105208211ac269903701d2032c34c8085205e52fc17481b70115032e031903d00c2411c042902f019640cc350811101d20414a5f90372082022c17484d308d606de3fb906b2b7104460658111206e05c68198063011a4124030904705a6019c143817101ce13ac043904082e30184823828700c640f4350808d2092021481782ff060a40d481c92fd2476240a088c063207a018482380cb20661a840469049008e0b4c042902f00ce40dc3b78287208213ac073830520720fbc1fa8c38819702348248047010a40bc18193e918ba5504aeb9911206a007481880830126018c81e806500c2411c0748105206e410417382cb0526134cbdc4063811a412402380630222032c818817120660894aa0417180c2411c0469049206e018c08290410ede032c8188293010a40bc0b8889d10a6240c81c889b2622044406c92db09ea3c84174821110920c4c12d903507d20d1438996b307be117422c83a32f09032e0888061208e40dc031810520821dbc06c95d720660ba41438171113a214c065417182220184823808d209240dc031810520821dbc96d84f502e2) (ReplayFast.packedGroup 6 0x116482480e50ed24a9415d873907d20edc9ef9038810f00fc23c80f480f301c4027903d00da40dc031903305d2011c7c7828525b6017c273807904160b4c07382ff206a024c04392fb261a1fd434c94930769021e03c804f207a01b4273820b05a6039c18280c280f3013c81e84e700da011c7c7903700c640cc14292db018e030ca78903501961a648ff903b007e021c44987f5262201dc03c938a810f013c81e84e701961a6422c83ff20d2021c81f80c700e23c8424684a927ea047c82281db240a40ba08fc5950cd2444a07dc1d7205d032e043903f2092013c81e84e700da031c06194f1206a018c819821500e240dc17480471f1e0a1400a92fd106e20fc980889111b20aec39b83970ebe147c254848f0bbe063407d40c7810e40fc04a804f207a139c038806d206e018c81982e9008e3e3c14292db01964c34063881a819740dc031903305d24b6c043903f012a011c7c7805f00e2202c44a90492952212c027903d09ce0a140d7869923fe116483483bb20760ffc821803f0b124b34815816d03aa40ba063c071206e018c81982e9008e3e3c14292db002a49241a2834f2781030e81c84e703c6079c0ec902b208a40bca018595241a19a4949864c810f013c81e842d0d32018c027903d00da4b8c81b9049010e0c1c81c840f013a139c038903305d2011c7c7828525b600547909225246615acc8e902b0b2216242ca8229208641143f1803503ce00dc0619047090e0a32061c0872072013c81e922500e240dc96d806320660ba42b5991d2056165482287c903ce1624821840f09ce011c7c7828500be022c96695a1131a22f486a408b808e061c7c74087809e40f420784e700e201b40238f8f206e018c819828525b653c481a91ef085a1a640fc92fd323240ec963803f0fe2230423e90430b1262fc81581e5208901c6027903d011601c482484dd0e6501c6027903d00da022c267903700c640cc17492db008e3e3c142808700e212f481c94f1318d022e0459045206e018c81982e925b6011c7c78285010e01c425e9039009e40f403680c32441022e81b806320660ba496d80471f1e0a140438071097a40e4027903d00da135427184db2082412481f830525c501c6043902b099e013c81e806d206e011c7c788812092022c82284d509b6410481f92e3085a01c43a593a3205d022e4409049010e40ac067804f207a40dc96d804727e6160c81d808b208201d4a45950c8117011c7c7803f019e013c81e903700c640cc14284d108f203d481f87f10cca57ea043c04f207a01b40238f8f206e018c8198285002a3c840b08163068a16442c485952086411426a84e309b64104824903f0416030c20792e3090e0bfc81a938b258e1fc44609493006e40ecb52962f23fd013e00a804f019e021a027c015009e0d149e0804f00c60ada03cc345002a053c9e0404f811601e482080471f1e40dc96d806320660ba414280c5009e082c82487e508ce40ec12f883f11b2032c06392f7207e1394a2181b6818f00542b58151018d032e031903300f2410406280471f1e40dc14282e904be4b1c3f8883f11b2223404592db009e082c82487e508ce40ec2389043002a4d6403b9031000e17d4226902f0ad6058c81581e5208a13a4906951d0ebe1f1c39d408b802a021e04381230115031635280c48117021c03480cb09b2137c81f808b2089032e03c9041206e018c81982e9008e3e3c14292db02ba077c062c6a104164122045c079208213a40238f8f25c6022c23398f12a8e1472045c079208240dc031903305d2011c7c7828525b64bcc824820b05fe1a8481a92fd107e4b1c44687f10892001c4604087a06e018c819804704a901e621c903700c640cc17480471f1e0a1496d9681010e11b4269904900f240d404d82ff01ce01a481580c51226017c46492fb14c24fac3f89311000a01fc0a9825a80f3018c81980471f1e40dc14282e909a611b4b4090490872021c00a821500f240e4182808b018a40aca1b8099013a40b481f81e1080a41149a586f9108a224c15d818d0925031600a8f2103ba07940eb902d208a40bc3e281bd0bde067a045c0632066085404984d3008e3e3c236903705d20a1496d805f002a232497d93eb0fe24c442b5807f04b6054c063407980c640cc10a809309a6011c7c7846d206e0ba414292db00be005403c92fb27d64c442b5825b069e031a03cc4d3008e3e3c236903700c640cc1748285002a078c815807904b620fc96387f11182001c0b1856b28c501e603183472065018e81b80471f1e018c17283032092022c8208079207a031434c829b019503160238f8f206e4b6c031830320920bec81a83012072022c8208079207a11b4062903125c207d481d803f05360216023811f1f1d01e6045904100c60c0481c82fb206a0c0c82482e501ca40dc96d80471f1e01e452a86b9207610b401f8479207e07ec042407980c60c0c8249037011641043b482fb206a4b6c0238f8f208e1ddc14f8485189a03141349031085a01e208fc1590ff20fac42994c28197011c7c792e10ed2032c0c740d3823a4112062c03d052201ec3f893150571022e03182fb206a0c0c824903725b6011c7c7808b208e0a7c3b380c5260640c2062d03700c60c0c824808b208e1d9c0238f8f053e0bec0358015043601e40629093207611fc6269759085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e434c8073001e0564ab5903d0ad64f82038c00d000e40ac81c81e3008e3e3c02f800b01d2002446487f100c640ec0388037007a40c4046c21b0016036406b80d5008e3e3c00a827704de1a6401a8c1d080e40fc152903d247e411a038c007205640e40f180471f1e017c00580e900124bba031c0471f1e00fc0384009801a40e4003902b0016035c0238f8f002a024c04a8001001240d481f806320620874849903b010a01c43f8880d02e651ea043c34f04b5021600580d9008e3e3c13c828504de40ca038c00b01d2011c7c78015010e01dca7c808c80c740e40238f8f000e40ac0b980471f1e0024003902b03c6002c074834901150036003902b2072078c00580e901ae011c7c78015068a00348198071012602540049035207e088c042903b212640c403194f9205e40dc0b6808a80c7005404990350446025481f800b01ae424c8188091205a00240008345000e40ac0f180e901b6011c7c784f9206e042404594ff00c61fc4406956b0ad6504c81e89ab208a199c2214063808e3e3c148800b01d2036c03d960f00c5022e0aa92b53119021681b8071012240b40048345000e40ac0f1800b008e3e3c00a808529f240bc0b683ef02aa4d0440a81a710ee03e2042c345000e40ac0238f8f010a20340b98154810b011c7c787f10536021a03cc0072056078c00580e9008e3e3c02f801529f240bc81b935307de523c81698ef20ad01c6003902b03c6011c7c7834525d640da031d03d090a12ca027c21b24290036003825306bd001e3e98007207a16248219037009e40cc17480471f1e0a1400580e900c6120c82094f9001a40bc1dd882f03061a64ad040638fa6001c81e8595208a162482180471f1e40dc0279033001603a437c882d1136003482084d50ca614142858693319e54043b493cf208d00363e98007207a16548228589208640dc0238f8f0016041c817818303b619544024007a06e013c81982e9008e3e3c14287d30ad6001c3f892c3258e003403180c504ba004c22440638fa615ac00387f12586003481b804f20660ba40238f8f050a4b1c00a904109a6111400982f304b5003600387f1206e013c81982e90fa615ac0238f8f08da11c48209043018a16140069044800f00540b080471f1e40dc0279033050a1f4c2b5800b01d20d1400390450b0a410c238808b00fd001e17480471f1e0a1400584df00c6076c81794f9273a05641e4800728c620fa031c00b01d2011c7c7805f02ba0314820846d00e1013e81b87d30ad6002c07480d5008e3e3c02f801502c21eec1ab835520720bac14d804f207a018c3f88fd513ae0604822902f09be117ca7c939d00e34fac000815880c7013c81e80471f1e40dc00a816106ae40e417587d30ad6002c074805f2586018c82384730e2e410c9a5904509be117cb294063802a05841ab903905d60d543e987bb0ad63c8403186990d5e00343cc858f2089018e36a8871008e3e3c00a816105360d5c81c83eb05d60d1400580e901b2017ca90903100c6410c9a5904509be117cba79517078e40d481f87c90e2a4122031c0471f1e00f414d83450016061c1e08cbd2092644404294f9205d013e00a816106aa1f4c3dd800b01b63c842c894670761003626f92c3001603a40238f8f00be112c226846d001a53e436f88c880170054027903d0016018c279904503ca40ac0b1800b009e40f403184f3208a07948158455018d018e027903d008e3e3c0319033001601c481581e3207201b4a78903501961fc496389e280e3030c03c904100e2013c81e903700c640cc17480471f1e0a1400a8165068a032c3f892c704b6097c00286992bf64f8481f81112075032e06180792082013c81e80471f1e40dc0319033050a021c34640c380f24104027903d00da011c7c7903700c640cc14292db018640e4a78903501961a6497e92c70fe203d42c49043030e4fba07ac04f207a01b4061903929e240d4065800b205607748168099322e039a065c0c32072002c03c9041009e40f40238f8f206e018c81980c7205607948228583208647f42a340c780f24104038804f207a018c819903725b6011c7c785890b2a410c82284830ca610b437c903f1136141434995008187002c027903d03c6079c0d2400b80f24104038804f207a01b481b806320660ba40238f8f050a4b6c0619035018e40ec01f8479010e29843f8809500164b1c81f825b09da53c41a39038818f030c81a809b00f24104038804f207a01b481b806320660ba40238f8f25b6017c20380c725f6025481f84ed29e2039c81c82ff0196454491240cb809e40f404a903f09da47f2063c0c3206a026c03c9041009e40f40369037018e1164a7880e708ae40e417f9150818f4c440238f8f00be40dc96d807100c640cc174804f207a13b481f80951006206414284f3208a545c4258079208213d4824876906260fa407280c3206a031c81c80cb0f8e0f94a6f8345072e0e9c12d902d001e0c240c940cba06e018c81982e925b6011c7c7805f00e2013c81e84ed207e025440588d900f2410427a90490ed21ce2063d03700c640cc17492db008e3e3c02f804f207a13b481f84f3208a545c4258079208213d482487692b39030e03c904100e2013c81e903700c640cc17480471f1e0a1496d805f01260854986952325f61a6442388bf0fea021c81d840728a2) (ReplayFast.packedGroup 6 0xd2068c2b50735033e34184530d910336018801f0281032e065812b025a2eea065cbdf0252357a064c0c717b604a46ac40c7825604b45db4009801241f483882cb20ed03165f981291b19030e63383851ad9024e049909102fa3efa049c16b02e63eba046c08d21ae05cc7ec408d830205bc7e1408b870e2c3a043d2370c99021672d8479202901fe340870480f3624c38c407589e61932039d8a91f6501c600d8133039901be160871e80c7554421480350d120b14027c49d0e3d011e123813f068100f601a91d9085262c200ac101016d003e3ca878d06c10036b098177030e3e8a005c9d3165e0ee41de8b28801300248b882d1229d002616a82cd2295001ea828e830dae3a1a001c3711a7d0006003902b002a1fb400a8345001e40cc00480471f1e0034000800b206e042417682e70006412481a903d0416475421e86d50d86567c81f4015801e40cc00480072056011c7c7800d205e05b4000800b01d2005481b810905da0b9c1758003209240d481c903d0416088c23998ab007a1fc49e1902c807b0e9ca889477252a1824852400fa9da0002006c009000240dc175903905ce40d4176904905d240cc06880cd000e40ac0238f8f000640f400687f1321215ac2b885752086122c822400d801653e40238f8f206e000c81e846d000e40ac074857680070004175903905ce40d4176904905d240cc06880cd000e40ac00580e901b603540238f8f002a3c8436291e106a20d64bcb81730ad63f54c8487f08003001c815800b01d2011c7c78001019e0034001807129f1003681b80471f1e0a14006903280070004023800b021200f481f902f009e40f4003902b1f1e003c81980030fe220349639225085a15ac34c98f911cd00f6003902b008e137426d803c800740bc0079033000e40ac0238f8f02da002c084903700de0004027903d01d201dc0318003207647fcb1586990ad6629c91788e6801f001c81580471f1e05b481b806f0002013c81e800b01d20364007903104365624a799047209222040399043109e121c9df400f800e40ac0238f8f02da40dc037800b01d20364c4687f10ff24c544298075206a5724007903880eb1fe442987f1111e40dc0378001009e40f400580e923aa478434c86b92092411c3b3869b12060fa481c96b30f8e1cd2006d0370002011c7c7800d27ad01c603a926880df00041a2806f206601c426a904509f2013c81e80cf000e40ac00580e9008e3e3c81b8109050a4f8c41e858329fd01c6003902b0016011c7c794f9205e239481b406f868a013c81e80cf000e40ac00580e9008e3e3c038903100ea4104a7c902f206e05b4148988d01164ba403787f129de214c406815b0ad64cf482380791fba412203cc00b00ea40dca7c902f009e40f43b384e3120641144ec903880eb013c81e80471f1e135426b904520921b1408e4071809e40f400580471f1e0034038826b00ea40bca7c84d501a501d60238f8f0eb201ba039c00b01d2135c34d94f9270901c600580d9009e40f4ac49047001a086c00380471f1e09c436290491102410ca7f84871591013e003902b0016011c26984e109be4104a7c803da09201d4822400d8436002c06c80471f1e09e41389037053e411cac486b512e640f2004c047255e3e3a000c0471f1e4abc003902b008e3e3c0b980072056003407d800d00e61fc49619315000e40ac0f2904503ba40b40048001206640dc01e835106b201c481e804f20620ae481a82230215013e00594f9000e40ac06c80d701aa011c7c780151e42086c027903b08f20a6420089db0d32111482182710ad64b84245904880e3002ca7c80072056079482281dd205a011c7c78f21023a476c978403d801653e400680730ff2235c42987f1262a001c81581dd205a00240009033206e03a406c80471f1e005401e9035001e40c494e9617054a1a64823876f090a1bfc395830e807b54440fe94b0801f084c9a1400d80120004819800d206e001c815800b01d2011c7c7805f259a00dc001803f007a4b5481d9031068a0232006c0151e42024c04a8091206a40fc81683a7252a17c43e24001800e40aca0c80012062084400687f1258e0d2c12d400d800240c40238f8f007a5064003902b001603a40b980768003011c7c78007205605cca0c800b01d240dc00683e90786506400580e9008e3e3c03b80730002003a006d03728320024003902b001603640238f8f001a003c0ee81e503ae40b4822902f29f201cc3f887fb258e227c038903d2d0241249e587d9068a0f8c9c5859880e3002c003902b03ae40bca7c81e5208a077481694190012036c06b80d5008e3e3c00a8f2123b601c403c903b0a0e1dbc3b4862d0c6101e602d8407006a083c10f825d0b261a649f040718016001c81581d7205e53e40f29045008e3e3c23c848300e240ea039c00b000e40ac0eb902f29f2079482280e9008e3e3cc39807f20764e74241903d00e34fcc821400fa06e5064003902b001603a406d80471f1e017c46492fb259a3ad43f89311000a15ac03f825d087e1a6465b400d800e40ac00580e9008e3e3c0498091019240d481696011079002681b800d008e3e3c0048291050a0214818821b2065002600580e9008e3e3c02f8007205640e40f1800925f64c4496e88c910561fc400680db00c640ec0389033069e1b4492483c9010e)) (q (ReplayFast.packedGroup 6 0x55e0ba93cd02ad1d2e16082de88df09041a1404588de2214022473d813659721d2c3a505011cee2368fec8e7335fc3158d668e6f5c9477a47358c3e186c7334733a4ae5df4a7043a9879e0ea238bc5c30b7e3332380c5370b3d1bfe3c6871a8df305ac88446ed800242bc16690b28dc327dc93f83e08dbf33dc3918cfc8daf032c55d8131161d1b46ba58c948d8747143b391868d7b32a4649836f15e90cb61f0832d12cd03c601d80f102f201da351c56b2eba39dc2da8b548d435d745bc8e650b963b2a02ac4c900aa131234fc69f1d421cb467b469f8e561ca4670469d8e6256f234dc2bf045b1a2411646938f52187c3e7468d90ba49c232ac1ed0b8249aa0d9c86b10da229441388b724e206cc32a977a8cef1c0ca9e4665a4e618d232ccda30e52366a32bc04325ce4b42329c5bf24e1193e38197a88c875decb468c148c630064c51462f8c3e0972316c9cd16e22f8c0948d628c4f1d8c85887612169188e3ca879302be04922c5cafb0b15188637986fd1c1117de61b86f1186117d66d5837b187d17c63aa94908bdf062c295931d2b6909760c5825c8bcb03742ccd6a50b311786b7c8bb08b5f08ec12180348b331eec9558fe481d703aca9a4595a3f21652064c0c916ce04c458345978a5e296a2cac52f2402296a2c7c58f31a204ac0948d608b1f2dbc55e81311621162e68f838116591616bdb8d7c818b03145cc4581ad8a5eea2bcc7231aa115de62b872318b115ce24e95f08ae35b646a7456fab0e15bc5de838f176515beac3838907022f322b6c5130ef1159e1c78e308a8f2d743918b5e8a174f1cb734509970e2cfc0f88aba8a0f217419c4505871e2c3a27dc58529062922276c4c109c75c7cb5544df9986365226dce091a7e0e0c73f44d9869a56da26bc5a30b3e103c2769232899b1d049e944c19c6a2e441c08d84897b1914a7d44b7833a17fa090c121034512ce7c28e0489633ab477644998b5615e2249c7ab2df5123e2358984891b1e6c4a9448b893259ba239c9372ebd0f1e3c983c688e313647e3418d8f0e06320f3c06703cd11be269940e819f1edc067445f85b249da226c6112d71112e3db9280889301ac4de44458f8e3b520e1c6051171063e0e1818e887b1ecc7bb443b8a5e62da080c101098110e60169508880b13bc325440389be607a200c32b301d0fbe26b97a487930bdc97b43c78a7a5d121e2c3d52a7d0f0e00d93c887831e74c0d40fd81fa287a1ddc7a115f90ade15b85ae876b541cc0143b186e25f9a1d1c3292e690e7637896ce8733397473886251cd10e5e02b927a86d705040a28059086d07760ee98a086b700c40b043558c1a19ea1a7c78f2c9902160428e5b08e211a4231900a810b02141a7847d08ea404a1a7d1a70906401a042c085235106363c6879503190d263128ffa866b062c88c42cb8ee60b2c3bc431588424982188d3370f810c3e321945284930924171430d8f6a5cfc19383d92d390c263078ab485330a6452d4307873e42f2181c60d0ced0bee36a877885eb1f64c2d874c810b02148da42f3851e47541d441b3826206ca12cd67104b2369c1c18de284b30dac1b88e3a82b759a4bd7401181d600e403b87f1101a4b0c047805f03ca137cafb8575259a00440ad825908990bc607386430eae4c22173c63f0946039a16dc75129210b5e3da981285a3480c3e289b105c50b3e120834305c60724a3842cb89d60fdc1fe810727890aee24e98b90a7e050c02c80512aa10ae638f871905fe1d7215bc2b70b6e5fba15bc2b70b76171c72842b7968e16b45a4429f8c22158214ccd5b0ce50a5e2d081132e350a4e18d833880c30d8c1b2830100c10a46155828f860209da146c61f25150346a3e871b07660342143c31d11d509ee320853729c109d6027879328d909269a4824884df4eac38f41d38dda1bac745419595aa1c8c569414782761574ba8405d87fa0c143ec826f039e13dc9e583e3064e066432787bb2dca0c143ec826f039e0f8c0cc964909ee074c1d38195013209d49ff94af0f8a5cdc3ce8787028e53d4770964f0e3e5aec02e84a684eb0c143ec826f039e0f8c0cc9649279613dc32781d3074e065419380990d021cfcaae871f04ea14342668059183a09b43dd83270fb20c1427b83652c7a42ac2c781470f3a1ac213ad82b094e44ecb5d426f8c12183cb2442658a621274c5c856684bb4a1412dc90b04ab21a44598781073909460369760844b402c25690088417412c87941f983f2082c62b4223a8ce115a10ac01d005e050a0fbc30107bd075e0eb81f6842712d42589182841f34fc69a84231a6d082e62981f9083a31220fdc139026658b20fccc4118a507d63a0965683cf040ca7841e381e658741f8833483bf139425341d588ce07520edc15909a657120e8c05700a607420ead49b137106de02f828505d24b320d7c1192d61069618f913b2f65064e08a819e831f03fc02880b8831b519c22d41838e8251f20becd0b105105c630f927c82bb1cb43948cee82ab187ca9285e482a33ab477d4007800e1b840a886f10dca3bf20a8c6e102a23c020a9ce0f1b760dac6a241518dc25f620a7c033058e0bfcb0c4123893a50fa08fc689009d0476017801b0495046e12182e28223046c1b1410b8e7e22aa07dc745285103e6215960c81eb56fca2740d3863e0cf44a7824702be) (q (ReplayFast.packedGroup 6 0x13e4012898b069a25144ba97830b9251bc7d683fd12f225f40f4852b0cc2230c451970d13010d36013830981c209363ce8093a40a0ff2036c60d28e101ae1f383f4804f0934c4d824d004a01b4034806b01260c242978f930b4e009c1a685a50c32199cad986fd0f85199e06b85bdae6e081a013c5bd004e005cae384308b7b038406b87cb04f90c26035824d00da01a40338027002e176c10b800d067e24cc3cb80850ac61844218409380d6093451f894500d2019c4aa809309fa51bc527406b849a009407080d700d6019c2de898b055608bc3338309310d199e0938667042e61fc2ed882c8ccf0384035806906be0f2c4fc95a3154a0ecc4dd806d104229ec30c89c70526215c8ee87cf0fa21ea4398883e8b7b2514126802501c201b4035806900ce199c29785bd0b9219bc1a685a50c321bf43e1838912da269c158835f2b461b541d9890713951f0e070806b00d2019c48d892705620d7cad186d50766241c4ac46fd86fa0dc4491466f81c2035c18445bd928a01ac033897512660ac42e686d50b7a0df44ea4667849a038406b8217061304f413ec20707f90936012806d00ce09f412681270612199c4a285d30cde20ac035806712ea28a451582b10f4a1fbc54f466781c2008c00b8666861309340708023002e0c24333d2ff02850c2613e824d024e00940358067128a6224184897514520ac453d85bf0daa570c51a89d50f4e1f0439488f5144e228c92b865314590c260368067061116f6070806b00d20d7cad1882107662774521424d849a01b403480670bba00343378932849b09f40348067049a24ccad9800d0cce16f42ec8821150226ba126c06d00ce0934337d5c30109093607092ff0b7a245cae1824c8b7b03840368069067e0ff43cb8791212e176213ec0e1147e2974ae185bd25fe25a413e8023002e050a2dec06d00ce28fc184d5c3052b1774042427d804a262c1268131138e20a440b424d80da019c7d590c12176119c7d7402581c2035c1268a3f04fa251401283fd06120a5427e88ed149d0c26126802501c20ff40f487c304fa251451f84f92f0656943088a7514ba14ac2de86611186228cb868a8e852b207c035806722a60a247fb427d849a28fc070806d00ce0094aed83fd0cda19bc042402584f2009413e424d8722038403580690046005c422883b126624e437e824d070e170cad1835f1376248c4ac83b324fe0a5448381430bb21864184483b908a038441d893d0bba0934a7e95a30f7656da422c845127a09341c389bb052a248a422c2791076182c126838712460094a27483b928a16cc3d2806b00d224cc37e824d0f8220ec1af88f313862562421c8b11365210609e94d10f2e158a012d47100490a560358069069e0f02126c37b0529009600b802504990a564f28391124d09f613e8289052920feb658a96903f01ac033829b103d20f60e283fc905301ac03388289077568c07043a986420ea241cc13d316120ce3028a12906318ccaaa4805827a2012417c0b505c520a612082aa904301b40358069069e27823e5c13d304e62c2070c0e1104220a43e5806900d60d3c4dd83c10f3a176453385da90531f2c070806b00d220a41a789bb078261fc416838f071a246ca62891f0e56252a416c06d00d2019c51f895514d22a5c2dc843f202a05cc87e482b9056170c2db8a50905728ac2d68a2890530384410c82106ee0e3c493482193ca0dd44aa47ef8daa1fba3e5c92b138e1f2c491481f85063fa213ec067052a09f41418fe0841b05bc7e840e1941603843918a1881c3287440f820d00d601a41b289bb0f16038438c877514161ca43e284b9140503860358069041a0d9419380e106be1d041f1420d943a038c03580270f1a083450887b9139e0dec4b887030e7e5daa106c0d700d2019c4108829125e08342ed8072905328741a687910f76273c1bd897130ce264c3958a0a904328744108a050f76207a410c9fd143a1b943c2806b00d216dc41087b506be28841d989070c56281c412c6030f89208650e881f939e0df4497481dab7a1e4ca70481b83fa5fd240cc7970fa60b141d7481793422a3a37accf50e5a3a7a374c8170dd23bfc37a8e848dd31ba436e8e7e902f313c63986db18ed123e2479021150a46da367c7950f221e5c367979321452056152896a90271c6438f82ff313d2046237869e901f1b543bc86ee90171ca46f7448fa772123c80c48099bea1cb465848078e5632ba402c6130ad11d363a6985d28f91dbe018802324fe4f94a2747658eca1dbc8c74803a26e44740d490be8e73359439c8d7090031e6cb088f8c8df7040c1fe46ef8dde5f5cb1d8e7d0dfa31c2377c6ef1d0e1bec63c46efac7258ec3778c4e8e2f1c5c67947fb8fb60f9a151c2a32d6d119623289768fef185c3e247eda36646ec23091c28fd762040988506896712cc732408f811e025483045f38be613bcc1547e995260f8a3f2c7bb0b423fbc3cb87e39dae56aa201c09108051f663cc87d38a7e14f401a47c98f92376c612838d1b451f263e48c7306e70dcc71a47c986f60ddc61b47bf882a44ea105d04b0416413425a91008f0338ec6f1837318f11dae1bd8da68ceb1f7c33a8bd90ce51d9e03784f1298d14162828b3f071234ba282c3830a091d8e28c87748ec32e6471d83811b191d667788ecf0c4a3c0a0bac3891b05) (ReplayFast.packedGroup 6 0x201c10085130c1a51c417a8e6b1cde332c5e78d3b046e04c418d87eb0526106c42d920f104e22a404f81b9124207a472e863b06050bd6068860d28e2080445c880705ea39fc66a8d45102e08dc34642f590ee0344001860d28e222e4403820109de202c17a837111871cac64d480b8c1a51c42898bb505ea340c405926b036207a41d9867b2896176217ac01720ca555c17a965689df34fc1c48b4e8403034400188771172080473f83c58e563352100d5d104021cac64181f52e09080600b86150f8a1e1492d8a3704021d0449f87db0e320f1427780e722924972403c8071bdd080628982012ab261841fd48c187664cb22f1c0172a621d0445887750f8a145c28784b930ba178c38c489d87120dc458c487790ee395444e88bd8e56331a44ec8771c06034444e8002917722c445d87c4913b3964455889490ef000c43b889d117222f446088c3119b39ac3958cca9187230c4d6872b175633343a0818b0c86186430d87db0f663322464c489315d230e7048e7317a2062c32186190c3639843d994d2917b034445c88bc91831c5c39588bfacf639ca45ec8bd135a574439597e919a922f6ae884da9173000c45c80d09177005c21e874103061dd428b84b929e250fa45cc0170e82443c45887c50eea145c25c943f0e320af43c68f7a8c3b23d4451861d11d522c600b910f0e821e143c38ec5127e43a43ba82fd26dd22aea38879d0e8225bc3ba937709720b8cc5782410e152296498812b1475227e3409858913b0344001889b8a26426a44bd47109b521de6f98de7071e2caa41dc3831a31202e5718aff156220ec098868d8d1a0a4a0d8c18b126206c4ada44d989b217be391872b19a51366c428e7c825f21dc6f74003912e202c068812f31ba001c37786d51136000c3758e6d09b222742c044d9a2ae36e41fb83b32ba22f4c2f7861909b1000e73e8003110e621244dcdef0dd637c2097c12f31b60344405812f11361c8c6a1889d86e2455c6dc489b90ee1e743918e6d22ae36e48f187a70a565a8c3e088f511462266143861d8d1e582a097c80b01a239ac6f78e7f025e000e00191571b6d04be29584a90f3a455cae891e31b6e2f4473987a7031616fc05dd5290f8204bc47a88a31166582cbbd85e90c3a02ea44bce570e46395244ac3831a6d223e3918e0c9017202c391888f1c19224e1bb8db8911f1c8c743888b86ee36e4391872b19a60e0c6a194c5071a313243bc7231be1202e70496c91b6e39f473f9885070634fca628a568d47005ca6e45f385fa08ac2f99890873750fc351893e81a321c40688e3f0736380472681f51b5a0df45a2439b9c8637b41cd857b802e558c94987470f621a04c57975911023f8c90385f3094e53c438196a730b2630400f8abf26da1dd21cdce4d1c8e14ac72483771b5a1ed43d1867f0e821cac66295810fb60ecc30c839b063634d4a6284af8e1625ba1cdc8d528aa21ac244839b056a50fa068c871101612bc3948e6b0e8207d406887b10d02558cc579293237a481c1ea80332e2103463a096ef0e8239ec73f81f51b6e1e9c18e8e55111614ac43b8e732abe23d443488eb0eea19f427c80d10af6398243bc0170e8228dc3ba87630a2261749ab877d8cd20fea257c8770e5212ba2f1c78d1d8912be40588711caa382473f852b0e82222c2578e7b2ac662bc94988810c3212241d986d50bc61df493144af895e223636a896e911739fcb3d888a895f1d04295955f11ea21a445188b32c1612bc2f186190fb61e343da893f23ae36da445c5ad1ce64de47304889870634d2443c24106860acc442d2ed07f9220e017979a91035cc490382da8be71e3cc1585f3288d21de3948e6a90eb1a043a8872090e71ec43a887dc90e3219472587231c8d219639287291cf9218e00b946d0336538424e83a704de1c749108517015257c2430c2c12e4601ba031c01700c610acaa8485d90aa0e9ca364855893a013c38e868127fd2146a7091470f262126303849d009e62742fe48479cb25f2473f4845802e1f4c86d8034907f180c31b87930f1a17e4388802490772bfc11b8b4e905b0e0c69f482b90421e62414c95f1043005c9d5481f8fea224a40bd8d91cb11fbe3a888aa8fb3005cbe947d1802e08f4bd886870fb11f0e25182f08ef7110c38c46a38d0e46f2350c6a30d411bf62ec87b314925214aaa453f8c0e1274a7085fd23da14fc0ce466f91863052333c6410b3d13663a89560869b10a414f4309874e0682112c21d281501162ba8044842f005c09c97e2829305245aa83751b7505261bb838f1631038e6398389182d0386c06816281af08947cd4093b1060ff2034c66d0f89019e7e2818121b1009e0b9816f1fb5009631b87da8047182ca384017804e038400b802325fe038c2ee4023804e005c01180d70ce2081a011c3fd01c1005e00b8025004e038497f82172f06632c8f54017804a01a40338023002e024c0a0800d12a9024e0128023002e024c0a08f933136085a049c025004e005c011814901c201a4033800d122e248c04998cb29fa2a04901915709b1024e070821710563cf40494025804e0c24013802501c751bcbc14025804a20a401388172ece251436a80e109f2038c06b852307fa1c0c0f48667069a1982333c5c90b7e28a21a6c8c511ee230c451955f0f8228e45438a590ef65c32012c0e1004e)))) (q (q (ReplayFast.packedGroup 6 0x17aa3a7d46f0d151b9e3738e7a8cab5de432a8e7f000651c430898e28cab5de43a7800328e218441c786548e9f0e3c70445f38e9e56021cdcec50fb617cc1cd48d387122d4a466cd0307122c62462c8c506fa0dec56448c596320e4461048bfa2ae22f66db837d169d22ee297883a8ceb19d43ed48b99cfe5b04739436bb1660daa455c7b1107e1e622f7d4c50bdd05260a498311c1d21c6001946f10e1225e06d8204912b19140734893841605cc06bc0d71f3e12ac25a8f9c911b40940b99108911739fc5a785bb1cc1222615a9548903304f4c13474d966a0aca21ec6f30db2312a11bc43d0e99083e3918db881570e2469f4003815662ec00140ab8156380c72c8895041e02ac72a82370e5622ac6634237846e02ae055820f0006383c40c8d2106e2427c6cc48198156382410787291c0222ac4d64017802e206239ec0170e791f9600b87e490ef005cc2f47d3802e1f4a33ac0170ce91f8e00b87e2872f005c1cb45af802e16ba2ccc0170b31179600b85e4865b005c19642e7802e0b9a432c01717b10b2e00b82ca84df005c1374147802e051a069c01701a506be00b81ae907f005cb16483b802e5ed20fdc01703f5069600b81a481f7005c07d474d802e1d32416c01725c5205e00b92149017005c8494807802e4f1201ec0170079200600b8fe48fef005c7bd47e7802e60423efc0172d2d1f0e00b8b648e2f005cb394711802e617237fc017299d1bf600b98628d23005c54e463f802e18fa346c017183919be00b97ea8c87005c71e4637802e5e82286c0170a19166e00b97de8967005cb524439802e5ec21e2c01708710ed600b94f0850f005ca5341ff802e07fa0a9c017293104be00b922081cf005c0734035802e00d2085c01723b102ae097820f015622ecc718e7e8157005c0558003041e04bc3d997c7087a042c3a0910f21c1042e346882c8157042c10780ab02a622fc39588ab0e2d054e055820f0f3a000c3e28607021647ac0a9828711560f12143c003041e042c09787b30f3a02ac8f587c50c0e054c455872b1d8a0f6414341539cfe39cc5e88e6b0c6e186432181892e7e5afa055c10b16d2042c097820f000602ac0a98507002e0c843ce87b32f8e10f4a3886170c8214dc9e995630fbe5b44a8187110c020e9ca9782df0e1663820a9c0030f3a39fc31b86410fed02ae0a9810b025e141c00b820f000610f454987b32f8e039c05582e3048251c42ee83b507b25cfc0de8eae82a7083c0018e7f213e5afa097c10b041e000c348812f096658440a986fd1cee2f546a28817153e166c45186190cdd1bf639597e908871d04a6382c10f2a1e34a1f83af08861f6a0a9c6fd1b42054a097c691041e1bfc097872b11563322097c6ff00061e743e286070216574419086912c2204bc73b8bd51cde186c321872b03120e8466a412f821658440018321041e1bfc3ce87c50c0e1a4409788c50e561f0c3f381f126ce22ac66547e7915633323e1d5d111562eaa37fc6910e5239341c78b448dfb1ed41ec96db2b325e8a348ce7f0d1f0e3c5a7459badb6166a085c20f0006042c44d85070e82009416094c707361e343ed468d87061ca469a468b8e522d12085c20f09b6000c3ce91e31c8e1cb4667810b250e12ba31bd6db2d7d108e3439784862f108c5a242f5acd60d8a107c003041e1c8c2f78e0d1d0e0b04b9e889281a33a1c726884701a239da107c0031cfe39f4704988505820ddcb9e8db6825f14a42d697808007000c097820f05e3005c3a0910f093a048c16882bd24da0bc2168c741093a048cade822b0f1a0bf4762420f841e08de72a87291c7d083e107812f0006443c34582370e825b7c3ba4237802e443c3a086370c0655849ab868d0a326172107c003025e083c17a831705a21ca411b42d185a2141a345c01701ca036c3e145078e56265a168c74105a24d5c3ed86ff057a51aa168d4710f3a1d042f698af12de1dd4385824105a10c5e73f8e091ce62f4445f8317099a398218bc7a503e20c5c30c888d0a490c5e3a087db0f6a5afa17ac003004a04ba11bc2371c990a1e1bb8c9a841f000c304839f025e133401296110ba6225ca38820f1efa1f12107c8470846083c1c18e00804b1d0431b8025107e4d5c3c787b5127e52c4a2e4201a8ea17f2097c20131b60804097800305ea395c37e85070c3218dc3208e752d46398c29487a5050e36e43da83d30fce1bbc003868b04d60c5a143c7a50a520c74143868b8d161a44aa242878f4a14a43e088f511460a1c347924e8a0f141c00186070f8a1e24a7046fd85ea08044458e0c8d1b18dcaab86fd0ce519563948e008a0f0bd44328e4a85eb1c8c100423791123802100c0030402181c11b87c5093a09ec16d85d3000e1c1440042378c6e181c24e883f29c217f4027878f23da62743ef420190ca391a097cdef000637cc0978201046e3eb468c837103ea364a11bcdef0e5237b2100cdf31bce1ca46f68fad1075034628091ac817714ac09685072e1d000e45c8003117a3952001c87701a2000c05d8b69002e169c30690652cea0ada05dc8b9119a034400188771172201c100823701762f5473b865516a902ee8ab80bb11860c743d382f48c3b1e443ca83231d8a496449f42f58a5625bc36a861d0f8102ee29584a917a239cc8ab818b1b6e1e9c4b786d5017508de06880031172) (q (ReplayFast.packedGroup 6 0x585c18083f682970e940a5833e935f26ac122823d134d26b63cb83252e3526ae19e8343027218da4d3c637042e0cfa4d0c3831b3d17d661585f4932f0df41c78bc09327559458d498d867a0cfc08e8e1493175bcc63e4989aa5e090484a498786ee0df459e49858c660a62372c6e505b9260607f82de92fb16042f5497b919603342cb497992f20ddc1be8b3e92f32f746d3497792ee0dc4baa49779a220e2459148bb8f3622ea157d3af055d25d682f95d3200e11dc809497392e6541c1be8c1e92e72b1c1bb8ac492db25b41b8837d158525c631b8427067d25b660683891589249e29786050bfe0a04493496b86ee0df459d496985c625769d782b285970b2c107426981b209a4bee49599b460e3c58f49558b9e170c5b5495386fa2b4a138c21b04e12546bff8142899302bc264494b8a7621922f9c3dd0be52516b5a8944928f01cc5b9857c928b2c0c1c78d24825704ac582457da10e408c883857d224d250e62e95410e3521963dd98528dcb367416f468f8ee61de443283f68acf145c28780e6887b2cf41c48d2c85f7333c3968e46815702ac17d86e5087a1a3a055c2fb0dca10f40558e0885f710f417d80ab0acd24f61c18b0c92730e0c6b5493387da197221ec6f10db20bec0558e0b087a0e0c6a0831f30ce1cac66849238722248a498c033003e092a497d66b06bd1f0e6c58389172d0b4e39c90ce815702ac165c2d30daa0b2a39bc52f0b491b9e39b8ede887b0bec1cec39d087a0e743738c48845708ac38e45818a62181425b81150bfd0bee055858105f60b4c36a87730f860ff217dc2fb015524ae08587988e732dcc1c48738866f036c32540e3866e0e440718ad2866f0cdc58549278f3614c43cc49058f36042c3f348d3848e0d04445c05105c50f1600f83c48bef0d9418f816302260cfa213c13f084d0bd619382f5075516062c085f7071a0e3c56986f11591165e21d85968c4362d42b145f78c4217da37bc43b0ba2165e21885968b231e4c2c88dcc8ceb4edc1fe463b8d961b3434194008bdf1ee41358a148b0302ac13587b90daa2852055c0ab0ddd10069cd8400815718ec05586f10bde160231dc0ab0dd61bc44694175822a068a0a6d55709ee595a055c007015605343dd82d30daa1bbc135844b171e09ac48281748157001c37b814d0f760b4c36a86ef169e09ac2258905015514b6846821502be1f921e3c63b0ce9074e31996f4829b001c0e9852d029a455c781414d83a63b3c5c785bb0f720b4c36a86ef04d60e246c1831f120a05341e38ee28a5b074c4938b8e884f04dc01a41d3800e1bdc73086ef0f721bdc16986d504d6074c5a7888b071234fc18f8905078e053473543c7878e44ea0a6c62b0a5a0d841b283b3029a109a493c38f1c651db63b68d8292470e3c61b491f96ee0e246b4491d845e20ba3e8d6831ad10c363da87d10619246eb578d86920b0c7c93f96951209245e6c18389171d100620098128acf159c5c64913876e24363128a88920b10e4a2749019c620e0c6c048f991f236641bd8c3091f30ddc1c68c2091ef144c4178dd72e125462478c9f706420cf411e82450f3a1a040d7971c91cf22bc1b88dc8919314e441d48bf84060ff2305c1150285135e3378716860b000c0aa8e8b1b7637cc3058bd509ae39dc18288e704b70ef493a861f0316096a182c15510e2000c7458e7f1b7637cc26b8e771cb20ef418e88bf1cde0c143e2860731c50c1600181490f0e0fdc1f3830505fa1c6a26bce7f09ae23c2305c87102aa36ec6f9860b1cee000c7458e7f119223c66a288eb86de2d52473d2551cdd23264648e5911cb184ca3848c9863a0ef445f8e6f118b1824a3848bf8f5a49d430f852b12162434459867f2a962324742460ba5fe052226bc72900da39320aac4d7029222fc0a4815500060df45a7837106fa2bfc1fb88c50f3a0f9c17e952f23c6141a0aac14909ae21c40018dbd1b6e364c5e1860b1b6a055447292551b652396991862e917f000c47241559b6a2f0c6c98dbd28be36bc6e488bf1a0605546d987291b5a0fdc16586d5076658fc6d8853713ba53820aac155178522fe6da8dbd1786364c0aa8db328e2181c45f48e587ee238e1fe88cda53e081a0aac52b031618bc93c81548c1736dc3948dad0c1a51c446642998a5e182c14c48df8ba2165a14cc8cb0ba20a6244cc52b11311c06319870091b3144c1aa44d7ae6e052497f8b690006052446f92ff11b20df45a687a116560ef41fe81e91512186430f86251696135c5a448d98006052446f92ff1b6a1e841fe83f703d20ecc54486190c3e236246fcdbd06fa2d5a46cc6251b6636c426bc609149214dc26b978e917f1ca46d648bd894a1c62447c3990c3e18ac72f44d78bba521426b4871b1ba083e1078b7b0e4622f23aac20f0eaa22f2107c20f11791deea5b82e28eab0ddc44741d380063a040e98e888cab1d4c3aa80e68af71d040c18ec526ae1e443c6877b0755000e00188d8859f0fec3a0818326ae43143ba40038caa62ec00188bf0e520b3c92a946f1c850b3e4388655117e1cac00182cf0a0e18440fa947111bd0b3e2ef88710caa22fc394800322ae51bc6d682cf06e234d2167c7410af60b3c3ba457b92de15ec38548dfae0a320a45fc8bf0ca9236673f80030e5251bc726474f80b6042a32ac0030caa1d3c5a748d78bb6) (ReplayFast.packedGroup 6 0x50c4fb41e183c20654120823d048a0adc2ec868114761e7404292250792139415886c7099e254400644e58d021e7435986b70e4225444f483f6899f021415286c5090a1b0cb2143c98d021c7c26385f1058e4c844fb41e1832a090411e82450d021cd44f582b70bb21a6451d8a1d00da22fc05f839f0a3e0fdc32a84cf09d21394273872128ee29640478279302e0a9453681e114aa40547e0901d204e408c52985750791078600882e913ae07847d08fc10696264a0f0c467007e447c8dc81e1036d287650e83fc95934894ba18720958f083c5aa457d9c9e390c3158e4088071a3438f407780ee0e64883916b069615f203bc077158e2b247e690151f423fe47e0902301da0ba42014ac988da447c87e91b9230207849544ac7a30e407c88191b5224647041749079080503ae075847d21012b0e5618fe908fa4572561c48308ea3f9a51fc08509b1065651f819493af446ca0490f6832b06544eb83fd157f513c3ce9229157d275e1fe81950f3a275c93f89f7157f0fdc5508775307e1d041f349d787fa06543ce8127042a015c0a1802900620fdc1d98aa10eea1cfc3a0954128e603ec10185d513ae10cc0424a858e7e62bc25c877494b3083c726872d19a9275eb088a588537275c6e041958e1e0adc2ec86ef204a2a140ca829b23192aee17f82c695732aec3918ab8956b123c26c4aaf8e361c7404e8820954f1c7c24d8636954b4bb41a142918e060a42242d1b3235a1214806405980b210ca022d01f1ff240347e08fa11fe64054022902295470e7c0424aa1a40a4e3a345c68b169d2a7eb2f9186952f021435987748d1f54c434744b98972611a525c33d06460a421c9ca971fd5019e53680671f820d2c1c94067a2f20ba4033803914952a7602b93ec952f457c23c9166952b28ac22e4a8f87aa1fda022c2cd0089296652c8a87950e0a0c1448ff8950f3fac14d915494db29b47f54347950e0d2c1a390ea950f497c8ad40119ff2439c8c0918b20f60a2400840779fd6458c236916680cf03cc142831326aa01da013c02700cd2a1651d888c94cb29941fa4a81a53a0fda53dd1b3204a605c23c9069238529e620388da94eb40948d9981708f2470c4e1906894e700c400f8142945350c41a1416da04a46ccc0b84792386146c50e91ef02ce28a489f848b221205b48e34a6f88f247bc8e14a6da2be119c8b14a6981b2081a532ca2b253e148a42fc34b22110e4e1c993d110be3ed49e18fc89477276c18f8a24911f47bc36945f7863e1ee42fb42238d6e519c91382228e6b1e7451d4399911e0e6439a8e7894c71ca45c7475b81be28ac3ad956109e66302530c0690ba9297601d8039000129666288c431889295e158828f07ed25d680f81771f7d123e4ba848e94ab05ccaf490fc94a705dc1a58fea94a305cc52890f0841b08348784a5188f2119c87d429185220fda527c05900b60d0a525c03f21052926af195d894874d8c909813f068516e62dc85cb0b622de22dccb890b723b2a07cc6110a6a0a7c2b18429026e03e43ec4a3fa62e5adc1a147698a360212361c6c3239646343b491c2947749fc4f087b92ffd28e6571872b169d28d65cd8efb03da2fd24e1c9c3145928c627e8ea6945b43341fe4a2b81ca0f9a514c4f308ae122c3234a27820e1482512c33d067e015c9084a218d7e0d9250fc05927ba00c40a14a1da46e43324eec9dd06852866b7892f528c1285e018819c8c771e8c3d28e24855f09ac38182af05c512d63da826b2ac61d1c381863a895712ac25a9084942708bc34b4a118e52341244cc8a31131199e29b87b30ccd282e2df8660940f1cac6404a0586f630ca170c2e13186039a2d6c5ad0b8616dc6ab45ad9a7216b469b4a03960616fc5844a0188a627fe2ee971a93fb1e444fcc5dd13591b5ea8c868d1bad032e36b80cb16d927b65708389190127962818e9893bf0b7417191d5296d265e4cb8aac8dd3277cb6696791c591a46072869081f31e5c07c43c78f660f1a1cec39d0dd121063098840897b1ecc25e409180063a02047c091011d1136299844c93c707142ad8144828f15440a341b781e606da0d2c79d0349278618f908c8d23037c34841db88da076a0f1c29b03c5075601f81d484cb181c13249b181ee6312031c95f00c50bde17b92f28e2f26c455043ad875a1c5a4efcbcb157207cc5f449dd80b250c24edd42530ca059240cc13d10325f024eac5cf13a905b60b68b7293a31edc3ca89d10c6d2766210841f16b124ae9d782e290ef1ec449540478f3a011cbcc475b8eb621da4ebc4211b7d27562db8b36925720fc49549d395260c844fb813711751a0e34197848fd303743f449d188a61b4a41dd35b0a6e20ea4e7c31f0f7209ac1b2879d02be5eb421c48f1952623c24e6c523098d272e21384390685271622989ac81f30c8c21380f90c6d14d63cb85350a661f623b2c37b13891916a3e86450e211b0e3b286c2938f5cbc76449c5ad8e34423b5d1cf0ed630ea4e1c4e909d655824e0cdd50b7e372a4dec131124126ee6bd85bf1abd26e63d287a71b9d1b9e18c8d9682373b0c37340b18162046a053c0a702351b3e3c586ce936f2c9c1584987b08608da37fc3f70c7a1bfc1fe495992b2261c36c896a92b302ac4ac86d9130f02ac4c38b21071e36924d8c9b106e25ab24d8cda50706343a180c2b30562))) (q (ReplayFast.packedGroup 6 0x2b605685228733083c068406780ce574402241a589ce28b2033c79d00ce1f12068c51b01a1019e0228805056e019c307851b07320694218c485086211dc23c90248863407c23f91c2834b019c022860f0a36201415b8399010a48940d2870487330114307851b0c12000c1cc864923820cc410780ab289e275c2dc43319d0e39342808e7680cf51c40338045037b184c30a839e80cf51c402286130c1e1754022860f0c2a611423080450c26183cb08875f07d20cc4218827907fa0fdc38182a5048208f40e281fd038e06f493f89f7067e276c4f5830524b21e440068a8f152a019a218c461008a185426c927f13ee0cfc54087910f2a1c2c1828a970ee210c436983fd08a227c226cc83d00891186022883d068510c63b8888e85ff46ccc0b8a6f204909a65a98b450a022d320c6d10508f243e203bcfff08c24002022c04500ee1bec52140f9a27e03be0b7910880ef01141f4879d01de09e407c875f0f8a51bc1fe989b24aa23a455f923726ca191c06a80ff048a08f43bc87750a6a25c438182a50e82543401886870bb607840b1819f00ee003419d855f0f32106404287bd0e2a0e641a2917281f303bc07c82b3031a03bc022823d04d227ac318927f00da0932134c0ef01f201140c6823d032a0ac4527879d0a6a25c420382ff14ae09a4b988a4706425364a484187911a061c0bb8fc485ff00c43ce831f05fe205a0caca4f013a10244b8418d81de03e415980f901de01143ce8245047a0ac40ca8a5724fe0c7c0c68137013a10c20c6c2b109b200b404b80d501be116c0c6851f091e287226cd27f026e0c7c3ce84318a6a20843cc82ff86b20fda0cac0ef01f20ac411e824530de0114847826913d614d44b88195244a128424d82ff15690656340879d08324bc43638fdd0642627c39040f981de011407c8a4f032a553419e83230d1a1c14a4886b50555065602280ef01f201fc527879d048208f44eb89eb12e214d4204819513ee0cfc3c88812832b03e452780ef008a275c4f5823d12e2102429a87050f3a0cec358949082db13645c384ff16b503e6077804502da513c19e922913d61e5c1828705032a03e452d851b010a48940d2c6b329210656484834282db03bc022879d0482091411e89d70e0a27ac4b88535006205b40ca80f914b60cec28d8223147d05b602280230bb503be022879d01de513c19e83430f2e1e443ca816d0f8a626c51b855b0abe069438585f0834b1cfca02416d808a03bc0b683430aba157c09f833d06461e74533889f0c0215820b6c0ef2452513c38783050dde0cf43cb80450f3a299c2ed889f03c210dc0b6829f110103be022879d01de1f140d285530abe27dc19f87910f2a0c94191880b315e1b1440942198d1e0ff20d2c0ef008a626c0d2953d14790696077804531361e743e285db032a04fc09b8555034a1c2cb189758834b1e74c4d86a10f8a54c410c81a50e1508661fe83f70eea29a4474874101fe1d2c1f340ef808a1a243878a530862264402d80ef265e1bbc08e8931049658c4036811f10421c7c56481e10b7247c410c4431808a1c3c529805b0f3a08fc2188a670bb61bbc30085eb067e0784318851b0b72094410cc2192049294e38780450d12276c377879d14ce176c0f084370b72223453a856596e61592482cae316322d148298ab08d13011493f80f50e1e24142ae843101ea1bbcae0932f049658c42fb806d023e1a24bf085b90e3e47c446d4431808a157409b879d047e299c377824d1016078428d8631086240944108407043201bc2c085b8920b011438789052b8217dc0118a3d8bb617c2482c31f01ea49fc022879d047e299c2ed85f10d0250b41e28904893f127c0734a3b898e37144498b24946f1e74abe83f69327264c562457d9c9a393c2be890693232a4c4c84a1d946e1c8c51e49e9869645a24ebc70f0e0a0a942fb49939126308a484c79d2b5908367e9820d02de57b47de46a195420ff20f0c1e10d4103be02d855d01dd227e19e8323068604fca27922928be25c42ed870d0be20c14bf084290a36236a2b0c797289e1584387863104a21b3a39aca6907e91b161fe870b0d1d17c61ce85f08c031844214952d12e117c621b85b903c229ea2dcc0030d420e642b2c649238d139691b83fc89b313f42818b5e849b157c214952d084d0786bae85b8832b609c2b2418d8c22132a022c18d06862214022418d8cea01160ca83e90f3a28ec0c6875f0f8a0ff41fb8abf048a08f41208aa114c208943bc87750e060a943a187450e82543415b8287010a0784345800d0676050c08a8119005203ec45f97910c2e180438a80452c4a09340b9834521ce242487141e18f3a06540c683fd157e09041228a61047a089455087790e061dd4a8680850e8a1d0c14382b70e820a943af8a3b07d201b492b84c7010e0e6438a910722d60d2c8b9418d832a07840c683c98e0a0aca0c6c195048a08f41208225031a136217fc51b117e147a126c18702e64372112c39f08661024b0c80310d0e1c7c17f83c8831b06540f082450482063412684e501090636912845b2a1a06340188721028608941fb44e58f3a29841fe44cf93ee0f9a126c24d143907860ca81e1067a48a41a182b305561e44a1886b90d6a0144171889e83c30654122823d0482133c0f084d8899f1a0421984090e3e00c42f883c9858e) (q (ReplayFast.packedGroup 6 0x72c22a8251051e095c02b93bd145a0cec02b828f0f3a1c3c21b823f035e17745b492f108622a1c26c44378e1e4e6c125828b0442136465a843084af011422a922904ae10964e190cd14c90a3e3ce827300ae0cec11e85610d5a1afc1584273a9460aca12bd229067a023c387828e8397094401f8045228a095c7d683fd07ee0e5c0e58272872f59243ba926d0c8a47e212bc251008a095c139c9fd067d095e12b833b04a2451413983970e1a1bbc212425784a201141a1833d0f2e1e4412b4397a28a09cc0c6c397031a0cf2212c33d067e015c0a185dd16d2289401891bb204a223421995e1158d0e5e19180f284e701141288397067e0cf402b821504e50e5e02287b713f10e4ec1683f684e71edc0d7825684a3571c01fc045007e1eec18f80f524fe513c3ce825128ce09cc1c998210bba2544512921a8727011401f944f24fe03d412882730f7609f2180ca4113de25845198a2f0c5e291213ec31f0f3a25445128a2084e70c7c3dd879d28ce14bc09b821f091a562a128c03f01ea49fc0228251007e011418f955d01ea49fc09b827d104109460a1802903c902962ee9431003e608495c859e807f00fc052825104e60c04189c18d06850c0628d8a4b067608f41cf870505620bcc147c501060909ce12889eb014a00fc28d804511e209cc1a1833f048a0e7c182863708a60a52139c9eb008a1e741398057067608f40d785dd16d211ec0d64273808a1edc19e82b305561e5c35c82578bba0a5a128c0a5007e084e2ee8b69090d029601f851b008a0294109834313ee08f418280f3068609144f5833f0c6e114c19287950f2208f44fb8251054a033c247880b124e0fdcb2481610e6d094619f89f713a20fdc1fe87511199084e052803f04260c8c19d82ab04a20a3c39a827684a300fc0528213027e27ac31b8791008a114c09b852f12125c6a109c137027e27ac022833d1176063611e80f38e0a295a052c4e5007e146c02283e904a20d0c4fb833f06460634164880f048e09f4387830512e2084cb2a828b09ce46248b4902121960ba4079988f0149084e22986ce831b0d0cb75899104260cfc4fb8343008a146c38786cf011e245441986ef060a2a042c49207051606344c984e713d1094613e825106760c8c1908791007e146c022842706021c34139827f04ae10b4203858102ea1bbc18284e7086246248b49021224a162417480f3260e063212bc1370a5e5c6c2ae82568603114c38786ce84a304dc09f803f0a3601143ce833d04a2203c11f870f04fa22ec213965505161364273848523861574c02825684fb035413e4251867a04dc09f8045007e264445d8213842624c422c4213acaa4cbc12b41e5863e1e742ee852c83bb1e742978a9c83974ae40abc5dd0b45043e3db883f0da5023e5278250807f00fc2ee808f121249fa047c04507ee043c0a5803f0bba0ff453483e727321ecc03d923726ca023c2c187410ff5023e297808f0b49043e01f85dd121227da01fc3f707fa081c06a923714d201143ce803f289e49fc07a831f0f76455c075921102be0d5c29798bd072e104c414954e81d71eec1b2821b0fca06bcac4946725e2605201fc04507ee0ff4534803f07ce01ec33387b3246e4d94075861728e103ae297859f011f59243ba407ba57261940b0403f8f3a1f144fb803f0abe0e7a01fc3fd246e4d943ba873107ee081c06a89f7008a48a402b85f1047a06bc47883010daa0a949438279257262ec19080e914d20a1c1d981e90ebe1e7401f8b69028600c408a922d075e021438a868b1126393494b8e4e807f1cc44fb80452452015c0d792b931760c842b583e90a8604dc21b8971033e192cbca83ff075e1e7c38a808f007e01ec075810f1c9a2d142e68e4481d72b0c1748313109e214c3fa92dd02ae11f424180eb02e643d20abc15708ea3eec80784d52ae9055e4ba8fbf03ba3f2a03dc07b0aa6043e449890516962d5c30f8b4c80f711dc1c9834b14764a5c6ee87291b8d00fe30081cb0c1e00fc8bf90e5222e07940878156807f00fc03d87f10fe6203443f84251126082c10981dd20b1183e06b8fb702ee2d120e5d17d1ff2461c0e591848c031804307847d090645ea307cff708ea3fd2300ca9f1ff117c691489f700ae01143ce87790eea1c2c35587b713a625422dcca790865120624085018bba10c2243c70f035907061d581c128e11206297883888f3467c23c919688f71edc920829688631404218848708f612048054563b02e578caf28a488a472fb47728df924d63aea03bc52300ee119c23c919a8a4746547fe846d232506360c68fc487331a042b041ad8a360e620d5cc751f22119c0d680010a4606ac84e4399873e0e622b0c8ef119200d22a9ce451c9e05c4721453598b63e5c85c4523a14e119c8544257873a1c2c28d848f041e13646dd833104ae3a12246c681091906c65608c0518062e745fc81b117f51406218850108fa11d48104501a022120c8d744fdafe2339c2e28af4897f51c425f877904721dd2273c4e709fa140c62c44e798d613fc62a4485890a2b5c2e48ad0873310c41cc44d9841e313a242c5cf0b9631b2033d3b71549011603380450cea0d0a033c885008b019c02292ff0bb511de88194f71f8111865b991c688a361e44464067808a57440338045037b06f41cf863127e204f4420874f0ac5) (ReplayFast.packedGroup 6 0x4ebc0cf806303dd09ce004804b047a091408b832113a61c1417982b0833f067c4b3411792e2045c0d8c44d03dd045e4b88687006208243ce833b0732001c3828161014a009c04780d901b60b1c3ae871a814b0f84104800b2266142439186e880970024104879d06860cf491481170f2e1e443ca83e1036250c44ee804b102605242ee8b69014a509491280730016465c801846723390296a18804b13fe09cc05243a38c922dcc8d043978a3605242ee8b6902da467a0d8c33d068648a41918427060a04fc3ca87910f2e00243ce81b11026126c1cb83a301b21d14521871b23d20aaa1d1c0bf07c20b1c2ed83a2872f1e7419e87970f2a1e449148813240e0e5c1a143c982c2192c39b41b1867a0d0c9148323027e06c406c82c7059a07ba1d1c20903c241bc7578cb90e5232ea0d8c33d068648a41918427060a0e8c07a81b087470d0c521833d0646109c1d183c888bf103c40943c994860d0c00482090f3a5094ad6807287470e8c22983c887470cf43c883430f3a0e5ead689ac86974cec5c84305894a1602180c7b30eae5e9a166c795154d0a662458607144600d2145c93514be2a0c2d48a6a82d71bb40b5905121ce0b3487142838df2434213fcb8b0fc509f624d871e84a319240138b73211640a48a190732255088608d8a8884275db42fd420d972a3af42e08ef683f3127c31f41ef83de1c9c392872319b907be37a87290e56337a0f2c0f515e50776393872b1e01054675681510962186c76e41cba21244fc8dd9769238e15d40b78b74838f45b48ba910922524d748d141b195ba2aa456f8aed15d6096c57b40f58e4e1cac5c7408fa6c6484c0258342808b45b4141918c8013002403383fc80130024022879d24fe51941fe4045801261b40048045011e03d4a3883fd07ee54c40e281c705be0bf44c384ce81eb0024022879d01ea006401680d501be27ac549893703de1c3c1828433090106364d5823f048e269a07ac08f01ea00243ce91eb2e6e084a07ac009008a26bc1209867110e00c429c94bd0f220632049c0310f6e2802047c009011e01ec0228991130e1e74049833f0f2e1e4447285dd133e5e52049c0930011023e4c88009008a1e74047833f026604f409c8b690bba03d48f581ac834b16e421840f58f3a1c3c38288c9135d023e19083250f221e5c4c88009008a03d40d889ff060a023c0d2848083630c843ca87910f2e2644004879d03621c241fe83f703fa62443ad88070e3506c607a83250f221e5c4c88009008a26bc4ff84530e09063615589ff0d721c1207ac32306421e543c8879700121e743e581951025011e281865e807f5e7c7294009807e0114004927f01ea0ff40c687bb063e1e7403694c5008e2784512853b212e09f40304047808e237a0c6c009289e01143dd831f007e06341b2821b24fe0ff407a879d2b8209ac0d889e1006214ec034886483631e7446f81371fe24e34ac5418d808a513c3dd831f0f3a057c512852f11be087c40b806d0c61002601f83fd040600248a2879d1542052e07d877481e729441064009807e011400480f300da0904540870f0dde0ff414584d900f6052c1cf81f922c243e4808834b02e62b120a5c5d1130a1aec2ca814b11b503ce004803f008a1e744c883f707fa01ec0c689f7067e1e5c3c88795064a0c8c84b80f303962a0449881b108b1072e25e8a2a8363080c3ad88072fd903ce022843908a603ca0c6c03f07fa01ec4c88009008a0cec02b818d15021e74387824b131a0a2c110852f0ba20a644c286bb0b2a13643cc859311b5063602b83fd00f6011411e81af01e61edc0c64009807e0d0c004806d07fa063c171414b8ba2237c20385968013072c19e83230f221e5c1a19229007e01144c883f707fa28dc1d9814b24b24ae4950983b212e023c46f870f060a1bbc13f800909fa06c20e5c03f008a27ac19e87910f2e0d0c1fe8a4b25720636147909681d700b4219845e807f00fc022818d24fe03d407594c503ba54c410c946f03961c2a0eec18d289e03ac11f803f298a01143dd831f01ea49fc3ce82512836117c0d781cb144a01820e5c7bb04fa07920c8d42d073103ae022818d0f760c7c07a927f289e00fc3ce9157039607740c883f728de3eb42ee921107660f2c1e8941b01d60d940168301054a60542b141dd8f7607741cb41918396063401f83a30321117e04b809d01aa037c4e64191808a1eec18f879d01ea506ca27823d24fe1f149908191086f10943f14191813a035406f8191098d109634387931042177443243a3831a011418f80f524fe00fc308955d026e54b441041cb831a00fc0e5946f04ae0e5e18f898c84af1c0c84741cb831a0c7c07a944f008a1e740e5939b04961c3cb7b85910745072ea278045285a273a0c6c18d07fa00fca3881cb097e095c21688ed0627145c07f84c684af011401f818d07ee3eb41fe9145072e51c412b956313ee0f9c06c8a8484af011401f818d07fa09442ee92b904ae0cec02b8fad07ee1e741cb921b0ac20874bac425787ee0ff47d69229067a517c1cb9164831b072c128803f228a095c21681a5031a0d0c19f8795011e131c189845f0e3d06360c6870d084a59541458057277a140426c4425808a0cf43cb87910149095e8a281cb04a2011422a845304ae0d0c4fb833f064a023c21c870f060a10942804257808a))))) (q (q (q (ReplayFast.packedGroup 6 0xd541cf4059a41e07ba028c00b011e02040258a290482002c0478081009628a4154823d020a4ebc010879d1f3207bc112920e80370f0c0b0400d8e4625e2005c00b064227dc91482450012012c0a1811512cd002e0058019005200241f080d5040a025c02581428017012c005824101de11ba005c04b00421e7408b800900360d0c0a4833f048a18dc11e806900960f84010879d00a2478c02c800d00160e5c15b919713b2065202cc33f064a0e5c0b240518012052419283e100b201dc006800b157201ec15b919700a206541528421068e2c7203dc79103021c048b280070e0a04849068803200a11f40284077864a058202cc14907c210c4042870508a6059415b800d017d006e0258a7300b200843ce8077240a01dc004804b14e601a41f080210f3a006c46c80bd257201cc00594710c06198c0ba8481056e459490d85a30fb223bca2c4051a32e400c23f91a2803701a401092b900e6006c306816a803700241f0806900964ae4039800b00ee29cc01086510f3a07bc046801b006e01443ec879700f609e489890eb2006075c0ce907e811b14545398143016e046408a8ab920fe01ee15b92030b3a132a03bc0090292012c539806908620214046889700f6598c03b408d80d200240a480850862012c53980210f3a19e404684f33042180c306923308ae1ab4253858d102501de00492a10f3a1c1435686b700ee09144a8408d80d219ec010406980421e74046806908de024c004802100da03cc1f0816b257202920b5c5470e4a298a079c4df0e461ca46e18ea9077a37da046c021011a1e74034408d811a0cfc1928343047a091401a804b004200242ec816101e5045e8f1839e81e70cfc3c8879706860f840bd800b01e6048408b96eb20b62ab2079c63328f2103c2d2408d8096287c00481490096176404692b900421834004879d2c0a03cc262828f08590236025800902924ae42ec80210f3a07bc3e2816b0cd603cc2bf81090b0e10b4209881280ef05241f082b305561c148f486b900ee002c6568a511f29012e01180218012082402580d515261fa40478097004254ac06f82090c96067c052808d2a6627d44f989fa833f24a44a4895b125a246412d8940812f54ac04b809902f6002c82d8918817f002c05f41818f2227120b9c105011d018e06c82768097012c120846f1256024c03180ef911650c205fc47920050296052818102de3ee2052d0d302e63f3a049c24113be1c0cc3740638096619c1908797064611bc09f8971074609043c8892b00120c943ca820900c6067c14b840f089e114c15c406380962424237404b80c6024c0258245017e045c19f814302320454a368031144a08f41128009041202944b38b690bba050c08a80310412052413993af090502965b485dd048a045c11e80090f3a0e6419683ab029204241e48fef0a2e11ec25c87c481270024025824500c602fc08b833f028604544b3806316d20024025823d048a02fc08b833f144a17740a18119022a51b410480a50126071c13940a58412001c382913f01de029208bc3210c6e053c16640f387c201dc079800a82131164a28842d01ca08aa05fc04b048a02fc11e8063044a00242ee8b6902120a0c22f81170c6e00d419f811502922da42ee80bf0412259c241c3e102d60f2492280730016120683f8aac82d71c0cbac8681315e1cfc8b74117841200c4343814313ee1b8423d816b094a045a22fc04b048a018c2ee810905062da411e8225001208243ce83970c6e00d419f8399022a0cb40a483c9248a5164039845f0ac50f261e481a500e6117e152847687930aa415198151d5e0d1c3f68da30db636921cbc0310d0e050c19f89f70f2211ec20789ac85071e7451283c30f2e1e443ca83210c6e059422f89ac8213018c5b485dd0096091411e822500120424068c75501a1042600482090096018c12280bf047a089428d8109060a050c08a833b16d217743ce82830d02024c4a881c7034a1adc04241c7847a002413c808f05520a8c06c96b3038e259c163430596d217744fb86e102d6002c1cb416b867e1e443cb89f70f3a05ec04782a301b23abc1a3989f02d63262049c79d012618dc1cc42838a36001c38291c3227e44240b7816c81272da42ee80310a72050c04989f7000e1c1414180a4821328941ad863680c7012c0318109011e0aa4082877883632e44b608b84832b2e444b58b1e8213012c122823d12e2042492a81948213012c11e824512e200c4085800904120e8c084819f82ca09ca0cac00900620c840cf410980c6012c11e824512e21a1c018810b001208241d1835b08f60654250849b081e02fc084833f0f220f22084c23d0d0e11ec207849b00120524018824502161e7419d8399036203641638109136e1dc455741b187c206c4005830488f7601c38c43058d0e106403b84a10a3901e6346980700f106c63438073196a157420c80f30942126c28e4063809608f412289710216002403181b1064200c41828605108a193427b961903dd11de7578347162d0c16018819e836300c40b2823d0012082413c83e10746068c0d8808f05520a8c06c82c7038f07842ed8eaf068e071c6d48da70dd6368a0d8c30503610e8e0188605094a12da182c03102ca0824182827387c207842ed8073022f002c1d140638012012c11e824512e200c408b832104e6) (q (ReplayFast.packedGroup 6 0xb0e00187410eea072413c8617250613342e9942520d2584414dc39f248a01cc536819513b206b48be900d05de43da141c6870f621d44a3396a7054a1b220cccaeb24e22b9a00bc5e70332005c3cc400d8012003414142958e461cac653400d801a0e3c0ca4283801209820f2c6f1041d023e04781e484c30984393872b1c65098665f8723197507ae0f981eb17d509461ba8af484473a8c3968cf883bb05448d841c183ae1cac394960b19b106fe0eb960b02b906c645c85cf036105760ae8e94837b1ca43958cb883770b340eb41ad9fae44bc8a0912d227244d4a8a846705ed02365a0808d1799061608d8ce90e52336a0b4c6190e62207206bc53501ae05a41054177972210845b7416783ba1b7a025c04b1579055e3968bd6821310b4084803302c103d65a38317169d033e102867a8043506c010839e811f03d43918aee80cf376c71a837517210086219878d017d002e005986d0041018e07c8177030a4362024c3230e0a0acc1568063011d0086005879d00422a4c1908d6f245227dc4d7824502664ae434380492c32019c557871905861284ab880cf0f7a00840058d6f152626bc4fb92b90d0e012438c807b080a103c0ab40cf8812103c0048703019e1ddc36685d72c224d94151856307ca01cc7578b3080f70664304853d094a17fa033c1ad001600846b781bb2c22019c54989af009258644fb8127001206f41d996b302ce1484361897900f506f60058021064207044fb41bb835a00840058d6f0ba906b6033804900420c840059229047a2a4c4d78009019e0bcc0d696b32fb906b60d680210642002c54989af1ade48a40249619047a019c06782f313ee4ae41d581bf16d2033c28d825110e106b6010800b1ade17720b3c0e507c9019e01092290552002c1908a93135e0124b0c868713ee04cc122823d1ade019c38240d180e611da033c0090f3a1584111839f0a3617745b4808501a10126005879d23d60084005832130ce1e740048d6f24522a4c4d789f7257217745b4806700921d0c39f839f02ce5acc047851d086205220b3c021245208f419082f3001635bc5b485dd001227dc95c83ab068e06ec7578658809347ac1cf80d1035a146c14d804905461044360825080cf002c01083211ade2da42ee89f724522a4c4d780090f3a0aa4033874507ca0702033c7050d661ac48f5840b0ed20342010c00b00ce26bc04d801900520084557406782ce019c010868700f21c64c338989081e428a0b3c0670042059c03cc01f006200ccb0c8161155e128403c41678e0605ca03cc2c701b24992033c0212c32002c010806702ce1102033c0210d0e1c6420480210016019c03c406980d2088478040798f96002428d87050292177413b406788121a1c3e5807900ce1b2203cc51b0f9600240a480670da60a9c14a40678f221edc19e85d300f1008600595d1001600840b38067135e026c06e84f5285e62bc22c4067801600840b380330826019cc57847b02e709044ef406782e6008401994f300ce0904156406782e6002c01084070f9600cca79841100121e7428d81490bba2da415682b100920d6c0338251060a0cec360417384c200820b3c09d081e26ba0a7c9af01b71a1c05fc14f04f9008600595d1004101e6004851b037a0cc2010c0790482008439f89de804301e41208021001624ac40c839f00120a0a03cc009001600841f08079017e036a0b0c68708f5036e40c8149073e158c0b98276817f002440c879d0ee22da41cf8149010a0cc40478343067a036406d81330f2e1e44c4f8161064901e603c80090016008440c851b02920e7c13b40798012002c010881902ce146c0a48aa30552023c1a1833d01aa036404081330f2e1e5419189af058e100c20c40218012059c0058021135e01e412094bd0bb9008604d80190052035406e80df08e654ac83a85d70c1250bc98c95eb004101e605f801f006200cc00585dd0f96103403c40bf817e17720b3c1670e2a54ba141c7690291059e005809d135e10243e580090f3a059c19e9571050617543de83310e7e146a141c00b013a26bc0b3833d08121f2c2ee828286630524196c085055209da141c4a500364c642d14167801602744d78791050626b40b3871508121f2c278800907c258440a48325864a146c28e8771020a158a192c009010a09dc9d78067054e0aa4757834720de326217dc4a526310a0e005809d135e10243e585d50f22002c04e89af08121f2c20a803113fd09de141972704ee46bc23491aa859b49c4490815d1d210a6e1418dc91a7a381cb938277303a0ee49e5919885070a0c3f641d783ae1ca43958cd6851f141c17d428388ca46b423591a884ef11d423191b684e7129420c4251800e0e7c3f691c3236645b421684ab10be0a6a068c39f01a1088639187291d4d045e08b81211d75075e672872d1d19071e3c6847a833f26d44cc41818e3e2aec38c4121883a10847504117883e108474740f3a39a0cc2077c95f0746272a05fd46f03dd02f63959062814b1cac3748b8504422e4a04bcaf715ce2bb453f8ae88127256494b408d83da07ac717407b9d7e3be476c8a7f1e1501de6f183751c7501a639287231d4101663c98b8b02150146128914307e24642025cb8903e22d02010cb8b01f62aba005c0210016023c9d7806701020414028804b14520904154877900b2) (ReplayFast.packedGroup 6 0x44fa0b0c4ff13c9053e006814f0642619c34f4117822e211a0a7c161001653140a74165a4fe002a024d867048201220b0c161063e059419d89df02ca058419d861d00930c7c0244165801a20420b0d867029f003434f40f98006177428d845904ed03be1288ca8817f3aec2e08ef2816f1d043ba84bb0e3101de03b8b9880f732cc5d7818b19e100360068009298a01ec0058751318e0af43f783df2f0d01ee00694c502e5009677887291d3500860b6826880374e34afc400d84c20034381864f0bde002a008c56300050036012946f004a00840368a930036091411e800d063e1e7421b801100120984012802100da27dc00d8245001a02ac1dd85d72c221f0447a80b700f61144c3c964701f101ee4fb8009017e01ec2b240bf9146049c10489e10c1644fc08c946d0dd21cac0cc40b780da27dc5498245047a0c7c004879d054a0aa40b283d70ace61e48f5820914e60894039845b010a28e2010c02500360044130800d004251bc02cc079054a15b40a78245047a49fc13981428043009400d8245047a004400680090042009c028c13724fd009e18b80be80430044012801b048a098400680ab063e00243ce8021056e1764028927f029e082415d860b144a19240138209068a09e415282a906be0614c0580b680a3144c92b8a18804f018c23040258036091411e801104c20034055831f068a002413c879d004e01e402891d300b25bac0778a9313ee109cc4d81370d0e082401286492eba176c0b2941102c2491415487772a1a072a0b2c92f07550586c3c8193030903be00d823d002209140288059001a474c013807901560c7c004927f026e626c077975d02ca1cc41868aae80a30034008801b004e01e4055831f04c201444fb82b70bb205d45128161032a49143bc4195873e46cc53d888d01e905860ba800d0022006c013807900a209141308009055205820bac00d0022006c0138079056e01444fb8127077602ac03d87c111ea228c0dd41618bb20adc1cf89f7024e02ac18f879d2dd629cc3058a2508b60eac1b283b307ae1e340b0859b104a43a404284a70d16224c2be4161841201cc05e809680f3091411e831f00121e743dd827f06ca0d84343815f0fd210e2028c261001a02ac008801b004e08f41228161035a0adc08480090f3a0144a228133062e208421c81bf00f21cc40b2405181560c7c0a18a2500a200a41af8365301649643c6847b0e36128c40340518292554c47a88a303ae06ac147841d0842348a013c01b048a08f40088261001a02ac18f875f00121e7415282a3032a474c02c96eb00a22a4c4fb989b12e204dc10486872aba1e641ac835d004e00943248b73211646448a191a5205200e417581e2804b181401288450e861932028c01b047a00441228195001a02ac18f879d00a209fc343927f033e109a028d1e923a65bac15182a5048a08f493f989b0012474c104805904f21e7409b831704de030420b81750c9201440138b72832b006c15182a5001a091411e826101560c7c3ce8205152627dc0e3827f104204541d787130329071e1cf81c6840b1e7400d8245001a0c7c11e820504fe0a94130827313c22084a2280d52ee509ce93f879d063e09fc343802905ee3e64212420584c2006c11e824502c20a8c152800d015649fc0e3c2b70bb229ec8d9845101e9070607d871a837f1f4c13941ada4fe00320b0d24d086a202c0b041ab838206fa0cac2a50ee50616324894682cb05248ef811b0e5606120a4cce3044502fe41080bf006903460d68b8a818300d4252826e804b2abc04d8821117a00d2008c261001a1e7484f87b50be61d0488787db00361dd4a858567287e00442f687c48037513c006c261001209e43ce800b0e820cfc11e82450eea006c190819513ee003495c82f3240a581406093793136144415b800308ba0a6a00dc26100161d0419f8775048a08f4887879d004a0344085946f003600440e3878d02c21024250893f064a496452d83bf26ad03461308009067e009400587410eea091411e910f01a25744b0c85130662145c00a8209087210cc0a4810926c617743d9853b052e06840d5899681a3009411e800b00121e7400d8011038e0c8c3c6803102c2128449f816512de47a4a85832524b20aa406c986d056e08140684025847a002c3a080090f3a009416887c5068e24fca1f878d0bda1f6a1a3c7410eea542c92c80d92bce4d5a19fc261001648a430e833c838f1d040e3877486631d04289850f064a24fc3c686470fb50c9692c864726ad0c8e3a0877506460c9400881c70f1a058449f84a1077e49643f043258a26174a0e3c01103be071a191c0250ba50c5e3f48b8b02c66142186d4df06cd0c163da83dd265501ee549807b135d0bde08c886485df1e943d18ecc859b20843cc98bd04c6042a130c00904c20e3c04741c9a4522a4c18f879d061906b63c99856829f002430a9075029d06563ce91e30019006e3a087b3099a0e6a008c741073500361908a93001600243ce8279001a1d042bd87c50c9e0f6c91489f7047a09143ba96170ace072400182c32e6e25c42ad855f0aaa006c92282090d0e108c039879920d207843eb8a6d002206540d683f103790b0e005857b15260f6c3a092290eea000c4fb879d0f8a07242b3864f2c2e0c840048279058607144d7801b0bba2da421190690535))) (q (ReplayFast.packedGroup 6 0x1ed418f800b0f3a0044ab19737065e191c2eb88d3010613cc274800328b60212008c089001a008c18f800b0022006401680d5126e0a2c03c808302c900460388089001a008c3da831f00161e740df823f014a175c0b7986b042e1c3c00840dd95a60e3459d40118f3a519c0058010814b00348e9802280e3008c052807101ba008c304801b001a0c7c3ce883b027249fa06ec023001a0294038831f001606fc0b7813901b90296052802b0016006407c40a58036008c006831f0f3a029434181ef2ac61d1c0b781fb042e09b40b640a5801a0c7c01180a50036002c3ce816f026604e4455888301f3092c0df40a5801604f430994d1023a029206ed39b05ad0226c3680228037002c25780230f3a47ac01188c5011254c40df8089047e008c0b78139027a04ccc368821003502263ce800d004606fc0b7813d0f6a0c7cc35813900161c1cc36893101120c0407c40898016022200dc00d0f6a0c7c005879d0fc6006c04440a5a52a0292011c13f0f3a003418f802301ba09b40ca81bf048e06420cac13f02de002cbce81be82db0f042c696ca81bb008c006831f001604fc0b681bf043609c494d80dd032a05bc53980d282db002c09f8023001a1ed418f955d0a5e089c0cf98230fb904fe0b78023001a1ed418f813f037e015c1b2815f144a5574a988820827f05bc011800d0f6a0c7c0df805706ca289429781ba80235adc008402382de00343da831f00161e7401181bf00ae04fc0a18951144a04641b280610d5e5ea209fc7b5063e04fc09b879d221e2084a3885550f31008e0b7800d0f6a1e74011816d037e015c340895082cb175c0b2416d801a05bc01182150f6a0c7c005816d30460666c3c836282db05bc005800d0f6a0c7c3ce816d0232044c030416d801a1ed418f981280471e74006831f02de05b41e28023027e06fc11f942d12e105b60b7800d0f6a0c7c005879d03560664c3c8060804705bc09f800d0f6a0c7c005879d035a008c0b681c703921e4c20081be8393003418f879d053e1a1412641c782da002c0e385310e1e22020e3c16d001a1ed418f879d14ed05b60069157004608240d6800b02de04fc3da87070dc606640dd81ef053e563c0f0816d231a40946f4899c8333002c2998557262e06620dfd44f001906ee005879d27d906b63ce800d063e1ed40b785510f321a040d5c16f001604dc00681630aa21ed418f879d00c1006e926801a82cb000c377870f05fd0226044870b073a05920cfc00b0f3a5364aa0416fa4fe00320a7c36906120492006c00d02de0ea40a741998e1a000c2b194590862000a0cbc01715ae319c2da8c6c832b002c4c641938d0250120c2d80102eb541cc20416f801651a40064165800658442e98a7a814b07440e640718c12065c0384059814a016461240a586f60292012c0250e4a3a620a7c00b300201de03b838d2f1101de0058972801b002403b800d029e4a4a006c00d00ed053e1ef82fd2eb101de004807680f310bca11834080ef002c03c878100f2002c391807682230ddc61140ef871a0dec32c40d981b20bf437282df09861dd2052c9531849019e03380a4816f1c8c6ff40a598e21c9462b4079801601e4046c7230ed501e600587c880ef31cc1b98dda80cf1ca42bb405987222c7a028c72b0e5a3a4a019c377004f1ca46114017802e17342d98ace802f318c2dd8ad0801b12bc005c02700a22a4c190800b0f7209acb7b927f289e044c4e798128017002c006805900a20c843ce80270d061ec454986812ffe1f62006c027001601441908a930f3a016400681fb0272005c3ce8051004e002c3d8832100b22a4c00681fb0f3204cc09e854100a20c84013879d050648a2006c067001a009c00580330d021d44ade869e80670164013800b0f620144190879d006629cc90f8a7680cf4a1c02840338f3a009c0288a930642002c02c813f026e00cc43b405993ee014602c831f004e09ac02887b706c20024033809b013a21d43f44067804e0c7c3ce826b2dee5eb40af87d880b301640054051804e014403c800a80a3009c0288059063e09acb7b82d700521dbc5124051804e016418f826b00a20b5a02cc00d004e0024033868100b21c8c03b407984d617da02cc7b10e064a4c3a381f70d9501260c588a4804f1e740138a9306420164a27823d048a01243f180790ede208203cc02700b20234549944f048a08f43ce832100921f8c93f94c5029e0034a3788210d0e01e4305815f0b320a941d7871302ce159c3bb40978a1a4872024c14f0f3a47ac02c8049029e009c03694c5289e49fca3796110012003484f82450642050c51282090bae182c08c946d0c920544883913d0dd205bc8a6408da89e091419087b507b25cfc08881c880b3009c1909867004e01240a7946f00da0b0a013c14f2ba202dc005808d004e0124a62814f00b2513a046c027016e002ca62814f001a00243ce80ef23c6584409382bb0412175c3248151227a28d404683ed03d611140528096804f03bc09f8137004e02dc00587bb298a0c7c006879d282e0b32013c0b7001653140a7831f001203bc09b813f062e009c019c0330fb103be0b280b7829e0124077824130ce3eb43ca80b705c503be02480ef029e0c7c18281738e82443c2b3877481df003400480670e5603ba024c049001a059a077c0ef198105b638285db03c2) (q (ReplayFast.packedGroup 6 0x11c028c60707ee1f143c48aab0499011e023805100d6002c046406b808e014404440478012011c028819e808f0b0c028806b00fe0dc409f800b093a07c44be81c3041e169c30c955302d223f41d983bd118e0fd468e8d1b03d2011a0f8c2c300a201ac03f8371027e002c3918d1d13760c8a03fc2c300a201ac09f849d03e209944be81c30b4e18640b491df07661cc41fa95bd0e3a52449d8807f23aa0ac20f8c00b00a21c8c6888bc50572372c4e081312aa623d442c88a306721a54c40413f8f8e3ea409f406b80160144035817d86e20bd2035c29500a30b0c03580511f5a3ada028c2c300d60144190849d001605f40f8837106ee345c1de81690b4e16fc4be8d0683e301ac161800b00a20c840be8279059207c4a378d0683e316fcaa988f511fa23fc42c88a3118e21ec14583830bc2305467f89a9134a07c431483b70cc24a5c1f783f2851734046c88bc102620a2cc40405180d60cbc005805106f60ddc198c72b17f90146035832f00161cac0288c98865f01ac192c18303570dc41bb8a0683071cac4c5406b8586517c17f82c30f8e01ac7d6818306e21cac63f81ab06470ef40b4d29702d2241a0c1c72b05863eb463e838915b901aea2f9327031a1d1403540d98e82060c3e280d907bd0c8683282fe862f060c1ed8172861b321c07c8c8a860b443c3a082f12b7a1e4c3c6824d1d890c063038a2300dd0b5e306953b0f8a1e2c3c382d6827f18343e2878723ca51b409f95bd009e52b4c2d865485ff181c24e926f0f0e56f43a280fb0ace132217bc5e32a62183428987c50eea1e2c3c3818d0e8a0b5c03542f58e461cac64842f3a4f21492037c49d00de21843c9824c85af0b04a60876729d219ba168c41b142506a65d48ca5193e328c2df8653223206a431a42c38172002c394800905850b3600588f8858f0fdc1fe88cd14d248dc143874a85870b0c1bb8a0485875e2c6cd40f9884203e215dd5310eea0fdc1fe87430406201a136c3f704da1f5437f42b986361b9a019c7030431009e15d8033004e0ae215dc0270066138a15cc00b289e1f2214dc74126f100ce019829a853f0a7cbc68c32853f0e3c1c68aca8537009c14bc72916650a4614883831c22384c0338e008523352469a80671a9507be59c8d288067513c01940ef8f6a1d0488780ee82231a043f340ef8be61a8c3ed4033804e03bc01380330e52044461940898e460962038c07106e22682038cd2706ee3422019c02700161ca42854027806607bca27802700e20e1c0444071840200cc03841ef8402009c00481ba804f009ca27820100661ca4038838707222c02038c1ef00e1063e6a6838718a9009e1008009031e0e1c1b88026831f1ca40c741c185fa0702147c6771a810a2e34a829284df0e240b54201840200cc1c481ef017908060058033040202260f78088840300cc005827d03df0b8c10a82dc82970894137406788420802019c14b03de019c019944f03de052c11280e283df052c0198285029607ba113cbe52fe5052e019814b289e089c141c2830111052ea9883fd07ee080c1e880e70a22052a064d479085a0322142d6e10e9a0aaa0abc15717590a0e1c480bc84ff17444bd427d8e561ca464241bbae5a5c1a0cfc723033d063e0dd8c1280670024019818f04fa019e1c3806684fb00cc0c7819f0e465c1a13bc72312ed063e0059713017302e4394818e84df360c3928d4e831f2c041b88b1a81730df41c48a10806700cc171821907fa521c0c78203068602e4139801d052100ce019826f00e20e1c1bd8d050e523432139d67712da0e4457c42718e561ca4bea80a484df002cb89800b044d09b6a9887750ec61444388877d0fc107e601681f884d300c44a54245850a0912130c68704f90946299834c828f20543874135826a051a04cc09910890936431885d10a10916269873a836704c40d942418f560d2211ec60506d617aa113c0bd0e521cac9a242258e5215e210dc135104108561fe83f7246e03fc1da407996ba2f5c03c8e92840b2e9c03c8c888113323c3968d4e80e302240384099813202742fe40bda0ce02f457242018b8649420fdc3832ec907de49e843c83d716dc2e789d507062c120e9ce2107065d8a0e3c7b507b20bd2064c7bb0c06071c27d81d2818f153cb0580c701922ada0f1c7a50f4624e431d4017aec60e1c00b41df92be13ec40041d18ac200d43cb84530b49073632698353191072e465843b0a5e17440668865028107263209556838f180c4184061a90601820dfd5532abe1f0a0decacd0b8e16fc2a28a028117022c56a419f8eca067a0ddc37b1a0906b61e7857a8357320c2e48c8c833f309c1b88c18832b1dd433d818d840603ea0b7cb631aa905b6b148d1482cb13ac27b8672827f1274ade860700de0ae427b8200827b1edc3ef41398c0e62ca08ec0030016606461f8003001660641c88b4281f3170cb054033801200ca052c7290e563272044c7290e563002019c00b00661f241c681bc8067002c3e480330379021630185fa80f316d4b9d407198121cb462b4051871a2fe2011c05119d5006e018802f08f61c6c0ef983f058d003687480e68007003400d800307b221ca008c133063e1e7411f8217102e1efcbfd40038046574401188c500e254c40068023003601c4001879d063e1a0c0c6400380e2022400d800d0046) (ReplayFast.packedGroup 6 0x90c0ad86112a5a02bcaa480f9018e16240af810f107e00f438a8134815f1844a968705025e090c11d9157001602bc0af85af02821132097c26b0ef5031e3098243047614bc3cd870504d6455c3dd910b2dee266c19584b3018e0744229868d028e168409a812f03fa4292057c52f0f361c14b2c826b0f765bdc4cd832b0966074422983a32632051a02ec705048616bc0e88453028e4c64097848b03fa02bc02e40c78e0a090c2d781d108a6051c17d9774816b00c400580ab032a00e470c9779128a177421081830e0607dc134867f2abe23d446788a30d2e08bc41782e305ba585406380b3057e133414c4093adda4a5a01cd46f032900c601c80b525fe02d40188039012623dc0c141938c2a4a3205ac039006202d400585db03260b8caa4823b0486026c07c808c83275d7401c8031001602acbbc9737128a10840c1870303c607dc41787c10cfe08bc5f0418380160552018c03900624bfc0c140318072002c0c1915701260454a9883fd07ee02c4c2181cd03d20f44073921300620b8c01fd3a90f0e43a2018c70300160a941cf85db2eba02ac0df88fd118e064c018977708b61ce481191b923621974233803e8327058c4cd90e88307060c049d7370073002c055809322ae00e40d487b904d607040e78193117e03ba0c9c5d9056e1a040c987530e62070a0e7c26b0f72442cbfe8162838705141d9864d252e212431682d28383626c0d9c61104d61dec01985db2a5a09443dc802f04d6090c08584b327f206aec3c96f68353455c00580ab0e0a54c41fb83b307a2159c3ba873128de051415b85d9252e18b479e91e30f8a073430382d28073024c005803900660452077d42d0caa064a01cc02705520a94049915701561c14a9883fd07ee0ecc1e8803901de067e45f812b81ce144415d40ef873e176415b8027001648dc22e93650eea0cb4398868b252e0e24b85403987fa002c13c82c924aa626c3af975d0bb6073491b873908ba4d9414391b922d6462c81191c1210e0ba4236803926d5024e00580930e060552049c00b2ef207ac055870503c607dc33f819502564c9c39880ef1626554c04991df11ea23ec1d98619119e2344b7883030d4e1764129835f1a66488cc3c88dd05a20aaa095c195001607dc33f870503c65de40f5856f015608242ed80d90f8223d447d88fd11462344463819f035606a44a284212d0a6204095854e8357094c15386a9087e2f247eb846d0cc106a62ed825108b62c4c0fb977903d606a4180817c83531ce432491b922b245aa0cfc0fd0319065600582968307002c0c140eb803203aa0c6c5f302d9060e0558729052105d630882610852126c16c84ca82db159c84d415b801604520aac7230a0904fe93c865c822b09bc11240d983f607ba017c02f0652098cc0940b9aa76002ca8c8dd7092e02e405a8615265203640e740b983fe0af4aa440898c2a535404440998012019a03fc6092eee0262033c07f0de21b6437980b9113a019a05cc1e500fd023605a82e30c2a0234b99407f80fe02e207cc2510c8501fe023807f2a92026cb9b808d07f901fe138946f008e4bfc023861507fa07f4be888e700fe496c1fb94d707662a3c0b69297120e186409f873103821fea072c0e5092e08ac24b84eb2879036608a8ee0811b07f405a82e32a920af407384972ff6375c37e96192d21022624e97e480ef192c98c8b5080e32e2c33780fb16a101461ea87110fee1e348744047808e1bc403882cd00e2011c36c86f10dd6096438b975902aa0b040284071808e1bc41654051808e1bcc36c86f100a20dc41078067851e3042028c0470de2230a023c2c328de01440238077000603e41618d0700e20224028804700ee000c033407180a2011c03b8003035601440238077000603e41618071011a02263918259062e110a038c051008e01dc0018d07011a019e0448051008e01dc00182c3116203640aa806700e103e6028804700ee000c161889b01110236028804700ee000c0c140778bea002c0ad40518012011c02898bb02d90146161946f00a201dc1be8371008e0b0c04688af124a18342d383c70b5902360468d6280a30b0c0ba98bb28de05d403b83710f4e011c6b187c111ea228c16180511aee03e46a3417582ea09dc03b8371031a0b0c2f183050f4e1cac3e08c8718fe322c44c88f480ef01dcc5d818d808e05b20bec49d12f901de03b8175a8de0b0a03bc07702ea05f4161872b031a1c8c6e88dd51b2e372c5e28d1103160fdc0d988c0831b517c2f18741194a325c64f8c7d1752328c93681310ca608dc4508843194105f60ba8723058609ec24e82f11b9e0b6c6cb8dcb13722f1468889bd0a52377c18d954282eb01dc023872b058e32aa03bc2c3008e05b444d8276808f011c03b966d008f0b0ca378047001209ca046c5c302a9011e005808d11ce011c161800b027e01fc16096152a620984a74824309ae0eb424b83b321da1c7209fc3f707660f3494b873124da1dd4287882d076a1c72046c0470586002ca9d82d700d601fa023c047011a002c3e38155058e04fc4739552827f23f446388f51166228c39581a906e20c32046c7c7058618347d487c507ee22fc3c38a2b100e0ed438d407f82fa0a52035c60d0a261dd40ca8731031a169c99c9296808f01ac0ba806b00160b0c023860701a201bc192406b8586)))) (q (q (ReplayFast.packedGroup 6 0xe2405e808f2dba19dc56f8af115c619fc4bf8527016a00a457340b595be036c57680ab2aa623f44639737155202bc575861f04ba49e431a40af8c2202acaa988fd118e05a4399817d076610ac0ef85da81172bb42e48ae280db01b456d839117ed01b61c383891581015e13596f6809b17346464029884200a201fc2f3120d00f60a686472aad00b6016800b002200f401f8391066100fe3958ae0807b002c008838f071a1cac560402d802200b439589ec805b00441c1838f23cd00a646788a30a92153c3bf95ca80431ee4135870314290046014801100da00440048020805300440048011289e49fc02b879d005a00a401087c50c2256a2016c011005a5744010402d8022513c11f927f00ae002c3ce8021005a050c53981190222005c05a402d847e05d44b840218022002c0674011802200b410c803f002225a4010802d25fe02ac008989b028a0ff410c8243007a3cfc3e292050c1a19b4868839f276e069411390bf071203d201ec72301950086010802d002203aa010c02d015e022c008802120ba423c02682c92a6200f413582790d320fa405583452c22175c7c6918d22da0ba412f9311109e0c2c96480ed227e4ea48444021a0ba423c01080d526c50086309905d211e0134135821901565f7401e93b70bb6206c0d9966b004102be008802d011602bc075c219007d02be86f908e811700b40088219007e022c171801112b9022e057802d011654c4069c19301190086031851b2eba00848e140af802200b410c803f011602bc0a280d307fa03668ab821914d248dc3ae83f7246e29a4a988207050e53a40838103056258641ab83510b5e14ec09285730611034e0a28011005a086405596110bae1c8c06590d0815f51bc045405d8f76042c3cd87c506ae0d4492a805d2aba20ac0d089e30c45022e008802d0432045202ec7bb04d25e5429c8034805b00441bf80fd005a017401e8243055e055202ec08b005a0dfc02e8154811700b43dd837f0022022c057403d84d6112c15684b3007a16ba057c0d92bbe17241bf8011015607dc33f928911ea233c057894508421a5c1178968815f1ca4a378b32805b00b40aa80110ada0a5a016c37f002200b43dc808b84d628540aa402d83a6036400880ab03ee19fcaaf88f5119e228c2ed95df0e522ccc045894508425a1434b891d0059022e06c81f703a6577c3948b330bb603f41bf825108b646ec21f802d016203e411d882e805b08245e4913e804f0ca4131823b0d350046069800901a60c7c0018011015e022c013802d0fd241944a786f730da2892013c0270022034c057870b0116513c11f824724fe000cc4d80eb0266033c28986d681d70c7c3ce8a2514e6253cb7b85e50d5e04f41f140af81a61e740089445015e034c93f8031015e034c3dc808b002249fc18f8027026e604c35a9327019d037e89080e681a7009c1bf80110e16022ca9883fd07ee080c1e880e70a225f32063c7bf315d005e3dd831f067a08fc93f8a73144a034c94d83648023005c0048027002e54c4063831f067a49fc05787b90062004406740b5ac2202ac08e955311ea228c18f89e1144a02d448383b306be61444a140b5824e186409c80b516f9033e394829e818f005c18f833d24fe015c11f897123a61e741e280ae816b49c44908c61071a387a00bc08b004e02aca98837f07fa0fdc1e983d103d20ecc56c8017018e2b340de87292aa64a5c47e8731118e1dd427c85670169031e1d983d3015614bc92a870b018e1dd408385bc818f1cc435993192d524a5a00bcad906fe0fdc1d983fd03d254c400b9553120e4a5c47e87390e62231c92a8775159a13e42b38729016b282c0c740af804e1c2a045c0270e1d00fe391808b07220e2460c4031863e1e743dc8a2513c25bdc08c86af0f31009e0188027007e1c0ca98805d013b22fc1fb83d10255017600580ab03ee19fc3d181950c1a144c993873100ba6394171882f019e4ebc2d382ab0f82094cbbf405d801607dc3d1867f2ef202ac117805d128a170c2108be10f8101760059737039500fe0138031001602ac382869904d6060c8ab88bf25fe0fdc1d983d1007e18343bd82430552626c0a2953101ce143431c84550ce65a4c08785a70e624a5c31687c51e623c347978f3b048a3cda01fc3f707a24bfc45f800b04fe0a141cf81451b3a00fc04e80df1276147c29a8723149900fe121826b01ce18e422a96930caa043a01ec15f2ded009e01880b5007a009c01f82dd05c620bc10a403f87ee0f44a9885670eea1cc41d987032dba455c3dd800b015608ec121946f16d2177494b82690b5e53d436b8539053218b4bca8f3d10425042013c0b5007a0fdc1e883fd00ba009c171803f05c1017601e8703006202d405785dd04d20fdc1e883fd2a62455c3dd80ab0b5e14e402e984303f2039c22786912dc64c643ba405d96d20fdc1d983fd001648dc9b2805c815f02bcb9b8026815f02d401e9255006214bc3cd83f707fa54c48ab87bb0156090c057815f06a620aa057c52f0f360ecc00597950b4e5cdc550805d8eea1cc494b872902dd00f605a91570062002c382826b2cb200f408a80eb0ef608ec121805d02be16bc29c84532dc6043c98c94f509ee122c99490cd0dad017611d87052cb209ac8ab87bb22165bdc4cd878b0656017201ec031016a1c14135812f0476) (q (ReplayFast.packedGroup 6 0x1041fb821907fa028c91b864b0a721a1ca08859e80835b740364027805a00440138b690bba045c1cf80af0a3646b2013c039004e00b40088086804f00340168039001600440a280270b1e029c0568041007b0f4455985370392002c0a287bb093a1254a3680e729060a04c72807506ca0a9406c803c815b029c559800b0b1e14dc0a287bb00ee0fd491b8a2716d2177405790c8814f002c2c78145014e596400e40a78016163c29b81450f760104303849d29c201dc25b98a510a901dea36948305020d8a013c03922ae00b40058145001a00e4008858f004e01065b485dd015e146c86440278016163c3dd81450082029c135868116d2177479e8ec102ce009c3bd83f5048601dc1cc835303a1029e005858f028a0072020c00b0b1e05142b58279246e010434c826b0d022da42ee90cd1e7a43248568ec102ce0b243bd88e1276e16bc8578fb107fe114c16c8a5d03b6430a020d23714d2002c0a2875d2c32059c05180d905660b740f3804081471eec10394e931ca090c15285af096614ec0af814e8083639417194370166200200ecb690bba02b2006c0390082028c304801d07ee1f14c2183d10f0e003200ec011005a02d401c802d01460104304800b0039028e01696110bae002c0a280110b1e3cf4020926f0117045c1834041805a00e4008804107f9021e005808d02cd010604591570c9258442eb81511f16069c1f4827903fa029cb6e87c507ee03ec9d4918b038a0f448e4908705da021c07080410592028a053c08b22ae1924b0885d702a23e2c8f582208117175cb08800b028a163c04391570c91021eaab8151219d01ee066844c805b51bc016405d800e1c142ed81e1238d00f69f3822b31ca0a8c045402d80725b7492a97370f3600e41f4800b04f200441a2803d0ad61eec29780cb00f60f4c1e88087044200b41fe87c503d223a45509237050e040c053877505be0b8c02e87310e261c54c5e941124865e542d3855901ae3a747528eab1d2e1ea40b840d7841614d406b810d259e0e52070c0e701f65a2c11540878042088203dc3f7007100f63cd8087007a19240a883f707660f4411085db03c21a7c1fe81e9154248dc14382df00f61dd48e090870e2a12b48df40878f72008434080e122160f4c043408b82f64452043c64902a2146c05781e10bb6470203ac26b2dee0e94885407384d601d43dc80730da501d63c9899b2cd6084a039d22500ea17e4bbb8163069d015e005808b119610ec02b8140805314c401485db047a1884bc88087242601ca072cf3d0f8902b6003870521a10076046836d01b6007421992572aa202b407285170f8a0ff41fb83b5307a0a1a00ec49d003a496c0c040cb8652098c10f8229045902f638280070bb6078428d80af238502e6c2183f707a20b9a045d2ff039500a6b3580288073002c00880390196022c14d80fc811700e4008800b011603e40858021022235d4295800b1626002c07c97790842046436d87a90cfe1ca4599872b0c1a144c087932701721f1439881450b1e3cc42a688a7114222a443c91dd017a543c1f58d308223002c01c80cb07f20a5a065c0390216032c3da85f30c7a039c28c909a8197002c589801102220464092808b01f2032c6ba862b0f5e5de415b843f0629032e00880390016022c07c810b02220464bbc86db0e52032c1908b328117626c01cc011022200e40958135064e044c1ec87bb0022022c76281668227002c58980f90232044c3958729021e2ccc1d094c1060206241d98d750d264ccc88c41358022002c09281c7064e00440058b130e522ccc395810f07425304180818907664cd46ba412b8256004400580fd0be6426c2b38296825700440888039001604640058b130f5204d407c867f02265de45b480fd0e521084599872b021e0bfc6ba852b0256551418d8d30826b162c6f5412f83164a2c09488232e7104ae30f800b0b160edc3e7890b121e21a412a88c7031615bc09581f30b9618d2095c00b16222bd444493fc824b35b45bc83811c4d047629888d702fa013ca5a821a82332e5471c83811b1104561288643085604ec2b441058e06558c3a385f3112a1ddc08282568227161471741118042042a087caf519260e04660410b8022002c07ec7230ec103e65b797cf1c39015e195811300ad03d6a98872b1345032ebe1872b19aa33b467d84210a525914b42867f019502d628d839f0ba602d2079c7291aa503b63948ea481d71cac67d40adaaa20394056925680a7014c00a40d582625a62067c62512664c92065c8a7115221e405ec69706661e0a05ac1172c2202bc8d640298c0a00a203dce9d00f63aaa057c0f31df228c4743408b864e0f64a60407b888a2a22036c72b00f5013ea7095bd009e5e4439e404d8022059a016c0110d3d00a62988212802300440148019005600b4125944f002200b4395806c805b0044014800b0e564e9c4c74029802200b43958029001201b2014c72b005200b400880ab0016455c368804d07120bd4035827c809b02f4035808e805300b4004802d00221cac02680290da2022c1c481f505e9022e0fa808e809b022c1c4804c80530044395802d0156554c47a88a3005209f4b6e8c83015e0c349918168815f036c6468adb0156554c47e88c72e6e08145d3852f251602bcc1940298156554c47988f50f420044395806d005a) (ReplayFast.packedGroup 6 0x17243e088fd118e003400b801b0eda00642f987b5001a1d043ed861902e65d242b8401ba2ae00660178031001a138c02680192da619d412b4019809a5b7400d804f001a0134b6e8019006200fc100822f04461724055955311ea23f40eb880902ae216445188b3118e042419a815d0a6e5b8c30c974901aa353a01fc04f001a006400896dd0062172405587a100b614dc24a848b08b25b8c30c803e80b702acaa988fd118e23cc8ee800d00b5013e01885c9001a004405581bf11fa231c47991dd24aa013c1fe838903d218d46b9405b809e0e245dc828d1ae5013e5bf8b8d0c6a49e4349404d8062011600b800d122d006600c802f80620034071402195160e341c38d2a803301140108018804709ac38187b92da6095cbee802f0102093a00cc04500621724055800d07761f0447e804f009a008c48d801909321f42011c0ab0b921f0447e800d00b6075c0a484990045016eb6e81cd0a7d00460088d86809b02ac2e483bb0f8223cc456800d009a016a027d255006202ac2e483bb0f8223cc456800d009e016e480891b0236149448383ed1c463acc714404f80620eec2e4804d81561ce418883fc80971f0447a88b30096046c01f404b9da62fbc6fd89b31dcd011600b80310156172476d87c111fa231c0068f031d9e1d6424c97491d7251bc74f4031801a3bcc006802b006100e609888b5066900c60068d85006200340228c730f6a012c1878039009a14dc32081052dc65b6c2168459202e285cbb7404d809600e425a9611001a3b4477f8ebb087e1ebc2f987b50e821f6c30c817302424982025c017001a3c02022c00d18e600c40068f0524aa5b0c0068ebb002e3c04b6e8df9063601147688677001a3aec5c8812d0bba09a429b96dd01720514036819d28d9011629487ab0932243c3c184930cfa1a7434f40298c0a00a45c84031801a36140188017001a3c042f9816d0d3d00e60068cf728de1cb47504031806200e2020c7a9151100e600696c28063005c0068ee517223c1478085cb0c3e5b746fc801b025e2fb2015cd85070a2e4200ccd5d1c35005e00680170e4e323a00bc75f02ce0e24047401197260e24782400d801a0044015804d0032513ca98824a8023005c026879d001a004404e91e3008a2a3200bc04d063e00c4042944f048e1e7411f8191009a0214a27823f048e49fc01881af0f760c7c3ce800d0072005c099882a80730134042944f047e091c93f8031035e1eec18f879d026e20aa018c039009a0214a27823f24fe049c04e831f0006003400881ab054601042eb961100b600c4150829d1ff100c6008804d010a49fca27823f007201042eb9611013a028c01880c7042d00c618f8209144a00c4031804b227d01068e9809e8073021404e8039009a49fc093831f0006003400880ad0082474c02d4041815a319c61e8c6d00ea021c030804080730134042927f024e028c04e8003001a004405a805b00725744022c729016500e6008800d009a000c93f812700b658442eb944f047e0c7c01c878d0f1e091c512860b009e0ebc62e870b0089013e008800d009a000c02d96110bae1ca4059804d00061e7400680111286013c1af864902a2602c8b580830512408a05ac00d009a021418f809d0022474c05b8003016a31b461e8c7b174a018463340b78006010405ac72928de02ce5b0838b1c2d02b636e80a6810b027404240a79c720e2c5ca405b98da30f463d8c5f00b6319a042c00d002202143958cc107162bd2020c99d18da30f463d8041032e319c4898c2e8147027400680110e4638ec63c838b1731027e18f879d078a109a04ec009009b004407a804c810f2e9436e8bf080eb31ec36e8f0880c30b04a6081b507662444992404f893a013ca3698af0f2a1e34030404d810e0044006837f00ea02741fe83f707a20134079409d810e0044be14087813a01d4006837f010e0ff41fb821904060f4407385110eea1d24385409d80ea00341bf8011010e0ff41fb83d1013a0e14026933a813b00341bf807507ee0f441d983fd03d2455c04f801115ae31b462f8c7b025a170453f809d018607f4073968b0c7e31a43328964813f00341bf8011010e0ff41fb809f070a51bc99d409fae6e02761e58c2f15ae0ecc0f48ba5011704a40134087801a00440428385229902163958c0a80eb004403a87231b1a0e145cc4075801a00443918c7880b729fc1f68a98809b159c3ba874301f60a1ca74824905c61c5402d831280831ea43d58c6480730664c119695302500b63948aca80370ff41fb81fd07a20382006c01101ea0032007d68b016200cc07d90e92e6e1dd43c9925b0d0e20842ee8b690866579cbfc811704d20772006c039001a00b404e802d00720034b6e800f07a222fc070400f8cee5b7408492ff30b60fd407d80e10eea099c28986710cd20d7c699800f1b1e520c0b18085003500b601c800d25fe002c008802d0e460312016c011007201341fb83cb07fa07a41d9800b1d6202dcc748027804e0a4c11782e305ba027c15a81b929964ff2013c85710b6219c41393fd03720ad4b74400d805a00e4008800d004e1774020984307fa0fdc07d83d10eea159c07393f502a65a848744041801605142c7804100db2da42ee808a8083002c2c7814516d2177479e926f16d2002c2c781450bba3cf433b826903ea5b743dd81a32142))) (q (ReplayFast.packedGroup 6 0x12e00097211aa5008600082731a260004139802080931cac35e4047808e0dbc1be8379177a002c5d2404780022f1c1c483911762002c5cf4019800209cc58883b11649004e0098018808b00640008b1100ce2c2a00ec00b003900fe48189b1109500f6ae784708007000c0008717007a002c63b403d814e000e02280031bfa0fdc1e68a9b007a1dd42b38ea50e523bfa01ec0450e862a6c01e80031bfa0fdc33782c1258a0b7a018c19b0181000e02480471dd23bfc0008de12e6e3af40258ef70062362400195d11e1258dc1de820d007d012e97f8049808e3ba40008de1063a2fc40c580491d7a14ac0258f090f5a0ef498f886b10da21bc46a88b7122219f42f484890f9a1c62025c0031b1200c600080311bc101260238ee90002378454d989b1dee096c784946f1d4a012416787410eea499c02840498e4a3c1a023c03d1dfe2a6c02282ff01d9011677f87231e0d00fe4ca9274807b03ac77f403186de2e5200ec00100b1004e005801c800b1384352807d2b22004c0029391088d00be6f180671bb100a66378029046208d4649402baf562e6a014cc73046233da013c047046a08ca012d5f1012e0cda011c001113a00044758dba804330a4b958c1a803b00040c2401b8002011a00cc0011c55005e10e824f001658c2008d801001638aa006c0012e99001ec698af480030004006894d0022001c507401187020e2c4df800b1305001e004800d000225344df8389152100060008007001600340088c7317220e2c71a401192460372003c009000300040068006801f2604372400781c60062000c00d001e000497f84ec8003003427680010156005c0078007001a455c1fb88bf00ae004427783b301be25540114001802e003c0008007001a13b40068e7f00660ff4b6e8057172207a40648ebb0b8a148a007c00d09da006c00780ab002e001c006915707fa0fdc0fe83b307a2039c01080110362241cb45861f0c7e2dfc1c48d728037006c00780ab002e00348ab83f707660ff400882070362041c049400f803a005c000801b22ae0ff41fb81fd07a2003c073401d801a13b4000800d07fa0fdcb6e8df91b0a2fb41d981e901162e4200bc017003a4bfc00d401d8036005c006801d004a00a4055800d000e455c00883f700ae258c1e883b3028a1434277895521da189a012c007002e000402b858f07ee0f2c1fe81e9076600346c28bed004e37e200bc017001a245c012802984de052a012c001001a13b48ab80d3001a004405580210f4213b427781b10a064a44b4f861f11fa231c33081e907ea0ecc0b48be703da2dfa00bc01b00d20004003946f011a51bc0068ef317222fb40f680bf0f762acc291803d0a6e01da003c025001a138c0038017004a02ac006915707ee0044277891f117e0ecc1e880e70b6e008e94b85112dd9005e01280ab001a00ac0118017005215c4017800d000e38dc3da802500461e9405585b30f8223f446380912e921864a69402f8f4a16cc3e088fd118e1894b9484da8053009400680070056008c055801700020b2425480290f4a16cc3e088fd118e23cc8ee875f2e825a1c3129325019e196c17c9253141a28243979110805700940038001001a455c01983fd07ee0eec0f483b300420784008890d123d009600684ed000200940068d8525fe0ff41fb96dd17222fb40f483b3011637e2014c18d1c6d0096003800d00023bcc76884ed001a455c01983fd07ee3c14b2281e90766189473f85b11511008e3e88ed0802f59fc7794007801a13b400b8001117e009400387b904d603ba003c3f7117e4bfc14283fd276e1c1400397dd06ae008c0c3816a804b00340008017003a22fc1fb83d101ce4bfc306850d004a07040a28963056e176407240258c1a1c1401181650d8651bc15b4023b1361762010cd79170a0e24779401d922e3c0200bc017001a078427691570022007401081cf0766008c0559297120e1cc439c860900e5008e7798ed1015e0902010c51b03c2176c3828007017a470c48b816109dd0076006800109da176c00b86152a9220bc10e81150119005e00b801b801a13b200bd157002e00340088069001a02ac48b89c72aa623f446380250e4a01e200bc01700020b24b0881450bae0fa413c800d068a258c00e90b30d3209ac85682e904be4c44427830b259203a4add401780f600040d9845b22ae003400b80ab2eba0eec277891f0bb61c148dd843f1dde2acc08e804a802f00040d99157001a00a48ab864902a20172000c001001a138c8ab8001001a138c0008017001a0a0a00bc01700360004055800d00d6004200dc04500030004006801880030034260800d002e006c97f8bed1b0a015c75d813119ee059cb6e80211d42028401196d3028a5bac0004023801a37e473f8ebb17da03245c88ee50b8a0122010cd851bf20c6c73f8bed1d7604c467b856d1722051438185c501923b940d080bb0316426416a88a48037059cb6e800d002e4bfc5f68ed11b0a39fc0118eff00363aec29481310b56152c45088ad216e1864aab8f051d663b9429f869e8037626c00b4019805631ca00bc019002e00342774019802e003473f4017802e00c40068d7907122e1200bc017003200c400691570041005e00c8031002e003400d876d007e041448087a3005d00fe00680170062006c3b68019096a0bbc017c0310156) (q (ReplayFast.packedGroup 5 0x7e00c801e80372cb40008b1506e20dec022800b0035005e00b80230016011200dc015004e574400d4027805a2b4a00dcad700362b4a008c001002100960009756801b0034010401f80021af200cc04f0025005e0098009002b012400c40058112001430394710066127400a801725ae5c6400f96910989007eb4880530995001600280158c0e12740688275023e048c38f871d00621e4c3a280fb0ace17e40548024800b127430387c5013600cc30385df09521e243ce879b0f161e14a5297e50bf2066c1d380052be2132c289850f0a2e159c53884490e7a0b94ba98773306a15ac00a875f04f21c0c8ff801f1eaa3dbc7b68f5f1ed6084401e9590803f007c7b38f231eca3d4c23887fd0085007e00f80270cae3c92013c211004e20dc426959125a23ca2013c8910ffe11c40218f26803f3d747ac8f5709c24e2200ac56b0f0e1e143c5879d0e165b2c987858306d20054796817f1eb500560148027037500163c494a5074e066c30385f92fca1e143c5879b0f3a026c019883514fa00d4289850f0a2e00542b3810108921cf400f80372ea660d4b33856b0ee60fec50d9663000a3d447a48f471e863d2cc348f44800b1d7c13c9663007600fc7b48f6f1e263d7c7b5846702f2001201fc03f1ee63c647c38f831eca07640bc809509ba06da01fc0f7009600fc78881d51eb1012e78b8f811ef23dc47b1817909c202540ec81b6807f03dc01f8f8903aa3c7a01fc06530d213847b38f61012a00fa01dcf311e823cd47968f3730d23cba01ac7892fca1e6c3ce94a5033629f40198835074e181c04d875f0bbe12a402a84c501d203fc05487750ef208e4c5782c5006a0ffc38582790076012c02c805f01e23cc479c8f331e763cdc23682eb012a13440ec937280b33c747898f151e363c6404a84d100ca00fa025c7f10ff221f442984911eda240c7ba403b9e563c3c7a68f4f1e9600ec0ac881f092100cea98806e8043004c01980208093004c010c009004100ce0058d85001601240058d851d6200cc025805900264bfc45f800105ee1b9202cc01307ee000417e82c107cd012e00983f7009600cc009805907fa003ca74820680b3004c00082c111c5012e00580131b0a2724b9b808d009500ce00580131b0a017402c80331d610166009805d07fa002c6c289c900b2018402d804b8e52012a030c00b040e041c84d8eb080b3004c02e83f707aa016400589c9033e1c1202ec00b1b0a0126000804880b325bc02c405b8016034a02cc05706de0df40058f7e80af00040098057003b026400e804e80af004c0008ddb00021cac3918ca90432378a027c00101325c4a026c0231a89) (ReplayFast.packedGroup 4 0xc0008006800700140018048800f00740094005972241b41a5800d1712002c5a08009008a255c002822f000e0bfc2f19615105e51bc5c08b9b00362af45b78b6900710016a378009008a001400d831b002e00345b785dd16d2003c06d81770fd62af430a87c51eb65a447be400f801a002c5a08b6916de001400d8b89001201144ab82ff0bc602345c08b9b00722af2002c00b168200345c481ad173600140158b8100022c94a378b69001e002402283190672163c1fb925b308601c2007c85710b64774463813f24e900360058b4106962e4400082f72299002e00480250089002600480108007002c001836f06fa0082001c0190712000400a8057001a000c6ed80130e061c8c017400d8d3200641c480570e0a0034011800f002600046ed89e704da007a011c3f70025003e00c80130d32015c382800d071200044f3800f079a067c011400f80260004515929f25fe376c1c983b5264e003c052400d8d3200641c4804d001a172c0138047002a1a6402b870500260fdc1d983fd03d2610c00089e7004602c44ef823b005201446f240298082186430f807f1ba5009e00c83890026015c3828001034e008c1fb83fd14d248dc1038287020e1dd43a0874b1199008e0008ddb003f1cac00f401980320082007c00f07f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41180 : (runProg 6 (evenMask 217) (s41180,get4 s41180 0) p41180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h76 h79 h88 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z6851,(R u1 Z4 1)⟩,⟨Z800,(R Z4424 u100 100),Z800,Z800⟩,⟨(R u1 Z1663 1),Z5062,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),(R Z5587 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z179,Z3635,Z7011,Z179⟩,⟨Z974,(R Z4666 u124 124),Z974,Z974⟩,⟨Z1835,Z5195,Z1835,Z1835⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5697 u100 100) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3866,Z7278,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z4788 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z5314,Z2044,Z2044⟩,⟨Z2691,(R (R Z5860 u114 114) u124 124),Z2691,Z2691⟩⟩,⟨⟨(R u28 Z563 28),(R Z4166 u114 114),(R Z7714 u88 88),(R u28 Z563 28)⟩,⟨(R u28 Z1406 28),(R (R Z4881 u76 76) u124 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2219,(R Z5403 u114 114),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z6626,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3451,Z6876,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4466,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5090 u100 100),Z1726,Z1726⟩,⟨Z2405,Z5618,Z2405,Z2405⟩⟩,⟨⟨Z267,Z3707,Z7064,Z267⟩,⟨(R u28 Z990 28),(R Z4722 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u117 Z1909 117),Z5213,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2623,(R (R Z5741 u114 114) u124 124),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),(R Z3984 u76 76),Z7380,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z4808 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,(R Z5340 u100 100),Z2080,Z2080⟩,⟨(R (R u117 Z2771 117) u125 125),Z6030,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4246 u124 124),Z7791,(R Z649 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4908,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2239,Z5436,Z2239,Z2239⟩,⟨(R u57 Z3019 57),Z6727,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z6896,(R u1 Z40 1)⟩,⟨Z901,(R (R Z4508 u100 100) u124 124),Z901,Z901⟩,⟨Z1779,(R Z5127 u100 100),Z1779,Z1779⟩,⟨Z2439,(R Z5654 u100 100),Z2439,Z2439⟩⟩,⟨⟨(R u7 Z302 7),Z3758,Z7153,(R u7 Z302 7)⟩,⟨(R u117 Z1058 117),(R Z4751 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z5245 u124 124),Z1963,Z1963⟩,⟨Z2656,(R Z5788 u124 124),Z2656,Z2656⟩⟩,⟨⟨(R Z487 u76 76),(R Z4020 u76 76),Z7485,(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),(R (R Z4836 u76 76) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2131,(R Z5358 u100 100),Z2131,Z2131⟩,⟨(R u117 Z2853 117),Z6166,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z685,Z4294,Z7843,Z685⟩,⟨Z1575,Z4953,Z1575,Z1575⟩,⟨Z2255,(R Z5458 u114 114),Z2255,Z2255⟩,⟨(R (R Z3092 u58 58) u64 64),Z6760,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3583,Z6926,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4590,Z943,Z943⟩,⟨Z1819,Z5157,Z1819,Z1819⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5674 u100 100) u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3823,Z7226,(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4771 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5266 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2672,(R Z5821 u124 124),Z2672,Z2672⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4076 u100 100),Z7610,(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1389 u92 92),(R (R Z4857 u76 76) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2183,(R Z5380 u124 124),Z2183,Z2183⟩,⟨(R u54 Z2881 54),Z6414,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z720 7),Z4351,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u79 79),(R Z5019 u124 124),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2310,(R Z5501 u124 124),Z2310,Z2310⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6795 u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,Z6857,(R u1 Z12 1)⟩,⟨(R (R Z807 u76 76) u79 79),(R Z4445 u114 114),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5067 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),(R (R Z5592 u100 100) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3647,Z7032,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R Z4675 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,Z5199,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5706 u100 100),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z386 u88 88),Z3881,Z7288,(R Z386 u88 88)⟩,⟨Z1193,(R Z4792 u76 76),Z1193,Z1193⟩,⟨Z2054,Z5318,Z2054,Z2054⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5868 u124 124),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z599,Z4179,(R Z7725 u88 88),Z599⟩,⟨(R u28 Z1410 28),(R (R Z4887 u76 76) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2224,(R Z5410 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2952 121),Z6670,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z6881,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4474 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R Z5100 u124 124),Z1743,Z1743⟩,⟨Z2411,(R Z5626 u114 114),Z2411,Z2411⟩⟩,⟨⟨Z286,Z3713,Z7075,Z286⟩,⟨Z1012,(R Z4734 u76 76),Z1012,Z1012⟩,⟨Z1924,(R Z5220 u124 124),Z1924,Z1924⟩,⟨Z2637,Z5751,Z2637,Z2637⟩⟩,⟨⟨Z452,(R Z3992 u76 76),Z7393,Z452⟩,⟨(R u121 Z1276 121),(R Z4813 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5345,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6098,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z653,Z4255,Z7799,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z4922,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2243,(R Z5441 u124 124),Z2243,Z2243⟩,⟨(R u57 Z3029 57),Z6736,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z6900,(R u65 Z62 65)⟩,⟨(R Z912 u114 114),Z4535,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1789,(R (R Z5132 u100 100) u114 114),Z1789,Z1789⟩,⟨(R Z2450 u79 79),(R Z5658 u100 100),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u7 Z308 7),Z3763,Z7163,(R u7 Z308 7)⟩,⟨Z1076,(R (R Z4756 u76 76) u100 100),Z1076,Z1076⟩,⟨(R Z1974 u118 118),(R Z5249 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2660,(R Z5796 u114 114),Z2660,Z2660⟩⟩,⟨⟨Z491,(R Z4024 u76 76),Z7508,Z491⟩,⟨(R u28 Z1347 28),(R (R Z4840 u76 76) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5363,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2857,Z6318,Z2857,Z2857⟩⟩,⟨⟨Z696,(R Z4308 u124 124),Z7850,Z696⟩,⟨Z1579,Z4982,Z1579,Z1579⟩,⟨Z2259,Z5466,Z2259,Z2259⟩,⟨Z3231,Z6767,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,Z6938,(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R Z4614 u124 124),Z950,Z950⟩,⟨Z1823,(R Z5170 u124 124),Z1823,Z1823⟩,⟨Z2489,(R Z5680 u100 100),Z2489,Z2489⟩⟩,⟨⟨Z334,Z3833,Z7258,Z334⟩,⟨(R u7 Z1135 7),(R Z4775 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5277,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2676,(R Z5830 u124 124),Z2676,Z2676⟩⟩,⟨⟨Z548,(R Z4114 u124 124),Z7625,Z548⟩,⟨Z1393,(R Z4861 u76 76),Z1393,Z1393⟩,⟨Z2188,(R Z5384 u114 114),Z2188,Z2188⟩,⟨Z2888,(R Z6502 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z758,Z4366,Z758,Z758⟩,⟨Z1606,(R Z5036 u114 114),Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5515 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,Z6861,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4450,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5076 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z5598,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,Z7048,(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z4688 u114 114) u124 124),Z982,Z982⟩,⟨(R Z1896 u53 53),Z5205,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u54 Z2572 54),Z5717,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u1 Z401 1),Z3886,Z7299,(R u1 Z401 1)⟩,⟨Z1206,(R (R Z4797 u76 76) u124 124),Z1206,Z1206⟩,⟨Z2064,Z5324,Z2064,Z2064⟩,⟨(R u117 Z2757 117),Z5974,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z621,Z4196,(R Z7730 u88 88),Z621⟩,⟨(R u28 Z1414 28),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2230,Z5418,Z2230,Z2230⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3473,Z6887,(R u65 Z32 65)⟩,⟨Z875,(R Z4487 u100 100),Z875,Z875⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5115 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2427,(R Z5638 u114 114),Z2427,Z2427⟩⟩,⟨⟨Z290,Z3733,(R Z7123 u88 88),Z290⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4739 u76 76) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1931,(R Z5229 u114 114),Z1931,Z1931⟩,⟨Z2644,(R Z5759 u124 124),Z2644,Z2644⟩⟩,⟨⟨Z459,(R Z4000 u76 76),Z7457,Z459⟩,⟨Z1288,(R (R Z4826 u76 76) u100 100),Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z5350 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,(R Z6126 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R Z674 u46 46),(R Z4268 u100 100),Z7812,(R Z674 u46 46)⟩,⟨(R Z1499 u125 125),Z4937,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2247,(R Z5445 u100 100),Z2247,Z2247⟩,⟨(R u121 Z3055 121),Z6744,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,Z6913,(R u65 Z66 65)⟩,⟨(R Z916 u114 114),Z4554,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1803,(R Z5137 u100 100),Z1803,Z1803⟩,⟨Z2454,(R Z5663 u100 100),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3780,Z7168,(R u7 Z316 7)⟩,⟨Z1082,(R Z4761 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5253 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2664,(R (R Z5805 u114 114) u124 124),Z2664,Z2664⟩⟩,⟨⟨Z500,(R Z4032 u76 76),Z7562,Z500⟩,⟨Z1378,(R (R Z4844 u76 76) u100 100),Z1378,Z1378⟩,⟨Z2166,Z5370,Z2166,Z2166⟩,⟨(R u117 Z2862 117),Z6346,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z703 u94 94),Z4319,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1584,(R (R Z4996 u100 100) u114 114),Z1584,Z1584⟩,⟨Z2269,Z5485,Z2269,Z2269⟩,⟨(R (R Z3235 u61 61) u64 64),Z6785,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z155,Z3606,Z6957,Z155⟩,⟨Z966,(R Z4628 u114 114),Z966,Z966⟩,⟨Z1827,(R Z5180 u114 114),Z1827,Z1827⟩,⟨Z2498,(R Z5686 u100 100),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z339 7),Z3854,Z7265,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z4779 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5290 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2680,(R Z5840 u114 114),Z2680,Z2680⟩⟩,⟨⟨Z553,Z4138,(R Z7641 u88 88),Z553⟩,⟨(R u28 Z1398 28),(R Z4867 u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2198,Z5390,Z2198,Z2198⟩,⟨Z2910,Z6570,Z2910,Z2910⟩⟩,⟨⟨Z774,Z4384,Z774,Z774⟩,⟨(R u28 Z1623 28),(R Z5049 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2330,(R Z5529 u100 100),Z2330,Z2330⟩,⟨Z3351,(R Z6818 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z6867,(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4458,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,Z5085,Z1706,Z1706⟩,⟨Z2401,Z5610,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3690,(R Z7057 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R Z4703 u124 124),Z986,Z986⟩,⟨Z1902,Z5209,Z1902,Z1902⟩,⟨Z2613,(R Z5732 u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),(R Z3976 u76 76),Z7366,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z4801 u76 76) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,(R Z5328 u100 100),Z2076,Z2076⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6002,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z635,Z4212,Z7774,Z635⟩,⟨Z1461,(R (R Z4901 u76 76) u124 124),Z1461,Z1461⟩,⟨Z2235,(R Z5431 u100 100),Z2235,Z2235⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6720 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z6892,(R u1 Z36 1)⟩,⟨Z887,(R Z4494 u100 100),Z887,Z887⟩,⟨Z1765,Z5122,Z1765,Z1765⟩,⟨Z2432,(R Z5645 u124 124),Z2432,Z2432⟩⟩,⟨⟨Z295,Z3741,Z7146,Z295⟩,⟨(R Z1046 u53 53),(R (R Z4745 u76 76) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,Z5236,Z1952,Z1952⟩,⟨Z2649,(R Z5776 u114 114),Z2649,Z2649⟩⟩,⟨⟨Z483,(R Z4010 u76 76),Z7470,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4831 u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z5354 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2849 u53 53),Z6146,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4282,Z7827,(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z4946 u114 114),Z1560,Z1560⟩,⟨Z2251,(R Z5451 u100 100),Z2251,Z2251⟩,⟨(R u121 Z3059 121),Z6755,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R Z6921 u88 88),(R u65 Z70 65)⟩,⟨Z935,Z4570,Z935,Z935⟩,⟨(R Z1814 u100 100),Z5145,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2472,(R (R Z5670 u100 100) u124 124),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z321 71),Z3817,Z7200,(R u71 Z321 71)⟩,⟨Z1108,(R Z4767 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2668,(R Z5814 u124 124),Z2668,Z2668⟩⟩,⟨⟨Z517,(R Z4046 u76 76),Z7598,Z517⟩,⟨Z1385,(R Z4849 u76 76),Z1385,Z1385⟩,⟨Z2173,Z5374,Z2173,Z2173⟩,⟨(R u117 Z2866 117),Z6378,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z713 7),Z4332,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,Z5012,Z1592,Z1592⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5496 u114 114),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3257,Z6790,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z163,Z3613,(R Z6987 u88 88),Z163⟩,⟨Z970,Z4646,Z970,Z970⟩,⟨Z1831,(R Z5190 u124 124),Z1831,Z1831⟩,⟨(R Z2505 u128 128),(R Z5692 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3861,Z7270,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z4784 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5302 u114 114),Z2030,Z2030⟩,⟨Z2684,(R Z5850 u124 124),Z2684,Z2684⟩⟩,⟨⟨Z557,Z4150,(R Z7705 u88 88),Z557⟩,⟨(R u28 Z1402 28),(R (R Z4874 u76 76) u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2210,(R Z5397 u114 114),Z2210,Z2210⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6606,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z782,(R Z4414 u124 124),Z782,Z782⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5058,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2342 u125 125),(R (R Z5575 u114 114) u124 124),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z6835 u88 88),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z6852,(R u1 Z5 1)⟩,⟨Z804,Z4426,Z804,Z804⟩,⟨(R u1 Z1666 1),Z5063,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),(R Z5588 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z188 u76 76),Z3642,Z7012,(R Z188 u76 76)⟩,⟨(R u28 Z975 28),(R Z4668 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,(R Z5196 u100 100),Z1836,Z1836⟩,⟨(R u121 Z2547 121),(R Z5699 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3868,Z7283,(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z4789 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R Z5315 u100 100),Z2047,Z2047⟩,⟨Z2699,(R Z5861 u114 114),Z2699,Z2699⟩⟩,⟨⟨Z564,(R Z4168 u114 114),(R Z7718 u88 88),Z564⟩,⟨(R u28 Z1407 28),(R Z4882 u76 76),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2220,(R Z5405 u114 114),Z2220,Z2220⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6630,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3452,Z6878,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5091,Z1729,Z1729⟩,⟨Z2406,(R Z5619 u114 114),Z2406,Z2406⟩⟩,⟨⟨Z268,Z3708,Z7070,Z268⟩,⟨Z999,(R Z4724 u124 124),Z999,Z999⟩,⟨(R u117 Z1911 117),Z5214,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2629,(R Z5742 u114 114),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z431 65),(R Z3986 u76 76),Z7388,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z4810 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u100 100),Z5341,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6050,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z650,(R Z4248 u124 124),Z7792,Z650⟩,⟨Z1484,Z4914,Z1484,Z1484⟩,⟨Z2240,(R Z5437 u114 114),Z2240,Z2240⟩,⟨(R u57 Z3020 57),Z6731,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z6897,(R u1 Z41 1)⟩,⟨Z902,(R Z4510 u100 100),Z902,Z902⟩,⟨Z1782,(R Z5128 u100 100),Z1782,Z1782⟩,⟨Z2441,(R Z5655 u100 100),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z304 7),Z3759,Z7154,(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),(R Z4752 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z5246,Z1965,Z1965⟩,⟨Z2657,(R Z5790 u114 114),Z2657,Z2657⟩⟩,⟨⟨(R Z488 u76 76),(R Z4021 u76 76),Z7486,(R Z488 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z4837 u76 76),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2136,(R Z5360 u100 100),Z2136,Z2136⟩,⟨(R u117 Z2854 117),Z6294,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z689,Z4295,Z7844,Z689⟩,⟨Z1576,(R Z4954 u100 100),Z1576,Z1576⟩,⟨Z2256,Z5461,Z2256,Z2256⟩,⟨(R u126 Z3205 126),Z6761,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3585,Z6928,(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4594,Z945,Z945⟩,⟨Z1820,Z5158,Z1820,Z1820⟩,⟨Z2482,(R Z5677 u100 100),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z329 71),Z3824,Z7234,(R u71 Z329 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z4772 u76 76) u100 100),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z5267,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2673,(R Z5825 u114 114),Z2673,Z2673⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4082,Z7614,(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1390 u92 92),(R Z4858 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2185,Z5381,Z2185,Z2185⟩,⟨(R u54 Z2882 54),Z6418,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u7 Z722 7),Z4358,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u79 79),Z5020,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5506 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z6804,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,Z6858,(R u1 Z13 1)⟩,⟨(R Z808 u79 79),(R Z4446 u114 114),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5071 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),(R Z5593 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3649,Z7034,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z979 28),(R Z4676 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1893,Z5200,Z1893,Z1893⟩,⟨(R u54 Z2561 54),(R (R Z5707 u100 100) u124 124),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z387,Z3882,Z7291,Z387⟩,⟨Z1203,(R (R Z4793 u76 76) u114 114),Z1203,Z1203⟩,⟨Z2055,Z5320,Z2055,Z2055⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5872 u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z609,(R Z4182 u124 124),(R Z7727 u88 88),Z609⟩,⟨(R u28 Z1411 28),(R Z4888 u76 76),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2225,Z5411,Z2225,Z2225⟩,⟨(R u121 Z2953 121),Z6690,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z6884,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4478 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5101,Z1756,Z1756⟩,⟨Z2413,(R Z5630 u124 124),Z2413,Z2413⟩⟩,⟨⟨Z287,Z3715,Z7078,Z287⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4735 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1925,Z5221,Z1925,Z1925⟩,⟨Z2640,(R Z5752 u124 124),Z2640,Z2640⟩⟩,⟨⟨Z453,(R Z3994 u76 76),Z7395,Z453⟩,⟨(R u121 Z1277 121),(R (R Z4814 u76 76) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z5346 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6110,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z654,Z4262,Z7801,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4925 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2244,Z5442,Z2244,Z2244⟩,⟨(R u57 Z3030 57),Z6740,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z6909,(R u65 Z63 65)⟩,⟨(R Z913 u114 114),Z4541,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1790,(R Z5133 u100 100),Z1790,Z1790⟩,⟨(R Z2451 u79 79),(R Z5660 u100 100),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u7 Z310 7),Z3764,Z7165,(R u7 Z310 7)⟩,⟨Z1077,(R Z4757 u76 76),Z1077,Z1077⟩,⟨(R Z1975 u118 118),(R Z5250 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2661,(R Z5800 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4026 u76 76) u114 114),Z7510,(R Z492 u76 76)⟩,⟨(R u28 Z1349 28),(R (R Z4841 u76 76) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5364,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2858,Z6322,Z2858,Z2858⟩⟩,⟨⟨(R Z699 u94 94),Z4310,Z7851,(R Z699 u94 94)⟩,⟨Z1580,(R Z4985 u114 114),Z1580,Z1580⟩,⟨Z2260,Z5470,Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),Z6774,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,Z6939,(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R Z4616 u124 124),Z952,Z952⟩,⟨Z1824,Z5175,Z1824,Z1824⟩,⟨Z2491,(R (R Z5681 u100 100) u114 114),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z335 7),Z3835,Z7261,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z4776 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5279 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2677,Z5831,Z2677,Z2677⟩⟩,⟨⟨(R u28 Z549 28),(R Z4116 u124 124),Z7627,(R u28 Z549 28)⟩,⟨(R u28 Z1395 28),(R (R Z4862 u76 76) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2189,Z5385,Z2189,Z2189⟩,⟨(R u54 Z2890 54),(R Z6506 u88 88),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z770,Z4368,Z770,Z770⟩,⟨(R u28 Z1611 28),(R Z5040 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2321 u61 61),(R Z5519 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z6814,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,Z6864,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4451,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5077,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z5599,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,Z7049,(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z4699,Z983,Z983⟩,⟨(R Z1897 u53 53),(R Z5206 u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2576,(R Z5719 u114 114),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),(R Z3927 u100 100),Z7300,(R u65 Z415 65)⟩,⟨Z1207,(R Z4798 u76 76),Z1207,Z1207⟩,⟨Z2070,(R Z5325 u124 124),Z2070,Z2070⟩,⟨(R u117 Z2758 117),(R Z5986 u88 88),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z625,Z4202,Z7769,Z625⟩,⟨(R u28 Z1415 28),(R (R Z4893 u76 76) u114 114),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2232,(R Z5419 u100 100),Z2232,Z2232⟩,⟨(R u121 Z2961 121),Z6716,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z6888,(R u65 Z33 65)⟩,⟨Z877,(R Z4488 u100 100),Z877,Z877⟩,⟨(R (R Z1762 u100 100) u114 114),Z5116,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2428,(R Z5640 u114 114),Z2428,Z2428⟩⟩,⟨⟨Z292,Z3735,(R Z7124 u88 88),Z292⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4741 u76 76),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u54 Z1936 54),(R Z5233 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2645,Z5761,Z2645,Z2645⟩⟩,⟨⟨Z472,(R (R Z4002 u76 76) u100 100),Z7459,Z472⟩,⟨(R u28 Z1290 28),(R Z4827 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2117 121),Z5351,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2833,Z6134,Z2833,Z2833⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4274,Z7813,(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z4939,Z1553,Z1553⟩,⟨Z2248,(R Z5446 u100 100),Z2248,Z2248⟩,⟨(R u121 Z3056 121),Z6749,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,Z6914,(R u65 Z67 65)⟩,⟨Z917,Z4556,Z917,Z917⟩,⟨Z1805,Z5138,Z1805,Z1805⟩,⟨Z2459,(R Z5665 u100 100),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3789,Z7193,(R u7 Z317 7)⟩,⟨(R u54 Z1086 54),(R (R Z4762 u76 76) u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1984 7),(R Z5255 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2665,(R Z5806 u114 114),Z2665,Z2665⟩⟩,⟨⟨Z503,(R Z4040 u76 76),(R Z7583 u88 88),Z503⟩,⟨Z1379,(R (R Z4846 u76 76) u100 100),Z1379,Z1379⟩,⟨Z2167,(R Z5371 u124 124),Z2167,Z2167⟩,⟨(R u117 Z2863 117),Z6350,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z704 u94 94),Z4320,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1586,(R Z4999 u100 100),Z1586,Z1586⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5486 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3254,Z6786,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z156,Z3609,Z6968,Z156⟩,⟨Z967,Z4631,Z967,Z967⟩,⟨Z1828,(R (R Z5181 u114 114) u124 124),Z1828,Z1828⟩,⟨(R Z2501 u128 128),(R (R Z5687 u100 100) u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3858,Z7266,(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z4781 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5296 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2681,(R (R Z5841 u114 114) u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u28 Z554 28),Z4139,Z7682,(R u28 Z554 28)⟩,⟨(R u28 Z1399 28),(R Z4868 u76 76),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2204,(R Z5391 u114 114),Z2204,Z2204⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6574,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z777,Z4392,Z777,Z777⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5054 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2332,(R (R Z5530 u100 100) u124 124),Z2332,Z2332⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z6869,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4460,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5086 u124 124),Z1712,Z1712⟩,⟨Z2402,(R Z5611 u114 114),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3691,Z7059,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R Z4704 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u117 Z1903 117),(R Z5210 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2616,Z5735,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z424 65),(R Z3978 u76 76),Z7373,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z4802 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u100 100),Z5333,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6006,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z644,Z4226,Z7777,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4903 u76 76) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2236,Z5432,Z2236,Z2236⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6723,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z6893,(R u1 Z37 1)⟩,⟨Z891,(R Z4495 u100 100),Z891,Z891⟩,⟨Z1770,Z5124,Z1770,Z1770⟩,⟨Z2433,(R Z5650 u124 124),Z2433,Z2433⟩⟩,⟨⟨Z296,Z3750,Z7147,Z296⟩,⟨(R Z1049 u53 53),(R Z4748 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,(R Z5241 u114 114),Z1954,Z1954⟩,⟨Z2651,(R (R Z5777 u114 114) u124 124),Z2651,Z2651⟩⟩,⟨⟨Z484,(R Z4012 u76 76),Z7471,Z484⟩,⟨Z1322,(R (R Z4832 u76 76) u114 114),Z1322,Z1322⟩,⟨(R u121 Z2125 121),(R Z5355 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2850,Z6150,Z2850,Z2850⟩⟩,⟨⟨Z679,Z4286,Z7828,Z679⟩,⟨Z1563,Z4949,Z1563,Z1563⟩,⟨Z2252,(R (R Z5452 u100 100) u124 124),Z2252,Z2252⟩,⟨(R u121 Z3060 121),Z6756,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z6923,(R u65 Z71 65)⟩,⟨Z938,Z4571,Z938,Z938⟩,⟨(R Z1815 u100 100),(R Z5146 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5671 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3818,Z7220,(R u71 Z322 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4768 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1992 7),Z5261,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2669,Z5815,Z2669,Z2669⟩⟩,⟨⟨Z518,(R Z4048 u76 76),Z7601,Z518⟩,⟨Z1386,(R Z4852 u76 76),Z1386,Z1386⟩,⟨Z2175,Z5375,Z2175,Z2175⟩,⟨Z2868,Z6386,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z714 7),Z4334,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1594,Z5013,Z1594,Z1594⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5497 u114 114) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6791,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3619,(R Z6988 u88 88),Z164⟩,⟨Z971,(R Z4650 u114 114),Z971,Z971⟩,⟨Z1832,(R Z5192 u124 124),Z1832,Z1832⟩,⟨(R Z2506 u128 128),(R (R Z5693 u100 100) u114 114),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3862,Z7273,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z4785 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z5305 u124 124),Z2038,Z2038⟩,⟨Z2685,(R Z5852 u124 124),Z2685,Z2685⟩⟩,⟨⟨(R u28 Z558 28),Z4154,(R Z7707 u88 88),(R u28 Z558 28)⟩,⟨(R u28 Z1403 28),(R Z4875 u76 76),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2212,Z5400,Z2212,Z2212⟩,⟨(R u57 Z2940 57),Z6610,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z783,Z4420,Z783,Z783⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5059,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2344 u125 125),(R Z5576 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R Z6837 u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,Z6854,(R u1 Z6 1)⟩,⟨(R (R Z805 u76 76) u79 79),Z4434,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),Z5065,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),(R Z5589 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3644,Z7023,(R (R Z189 u76 76) u100 100)⟩,⟨Z976,Z4670,Z976,Z976⟩,⟨Z1837,Z5197,Z1837,Z1837⟩,⟨(R u121 Z2548 121),(R (R Z5700 u100 100) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3875,Z7285,(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z4790 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z5316,Z2052,Z2052⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z5862 u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u28 Z565 28),Z4172,(R Z7719 u88 88),(R u28 Z565 28)⟩,⟨(R u28 Z1408 28),(R (R Z4883 u76 76) u114 114),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2222,(R (R Z5406 u114 114) u124 124),Z2222,Z2222⟩,⟨(R u121 Z2949 121),Z6634,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,Z6879,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4469 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5096 u114 114),Z1734,Z1734⟩,⟨Z2407,Z5620,Z2407,Z2407⟩⟩,⟨⟨Z270,Z3710,Z7073,Z270⟩,⟨Z1000,(R Z4730 u124 124),Z1000,Z1000⟩,⟨(R u117 Z1914 117),Z5215,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2632,(R Z5745 u124 124),Z2632,Z2632⟩⟩,⟨⟨Z436,(R Z3988 u76 76),Z7390,Z436⟩,⟨(R u121 Z1271 121),(R (R Z4811 u76 76) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u100 100),Z5342,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6074,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R Z651 u79 79),Z4253,Z7794,(R Z651 u79 79)⟩,⟨Z1485,(R Z4919 u124 124),Z1485,Z1485⟩,⟨Z2241,Z5438,Z2241,Z2241⟩,⟨(R u57 Z3021 57),Z6732,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z6898,(R u1 Z42 1)⟩,⟨Z904,(R Z4512 u100 100),Z904,Z904⟩,⟨Z1787,(R Z5129 u100 100),Z1787,Z1787⟩,⟨Z2444,(R Z5656 u100 100),Z2444,Z2444⟩⟩,⟨⟨(R u7 Z305 7),Z3760,Z7155,(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z4753 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),(R Z5247 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2658,(R Z5794 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R Z489 u76 76),(R Z4022 u76 76),(R Z7490 u88 88),(R Z489 u76 76)⟩,⟨Z1341,(R (R Z4838 u76 76) u100 100),Z1341,Z1341⟩,⟨Z2140,(R (R Z5361 u100 100) u124 124),Z2140,Z2140⟩,⟨(R u117 Z2855 117),Z6298,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z691,Z4296,Z7845,Z691⟩,⟨Z1577,Z4963,Z1577,Z1577⟩,⟨Z2257,(R Z5462 u124 124),Z2257,Z2257⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6762,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3586,Z6934,(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4596,Z947,Z947⟩,⟨Z1821,Z5160,Z1821,Z1821⟩,⟨Z2485,(R (R Z5678 u100 100) u124 124),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z332 71),Z3825,(R Z7240 u88 88),(R u71 Z332 71)⟩,⟨Z1129,(R Z4773 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5271 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2674,(R (R Z5826 u114 114) u124 124),Z2674,Z2674⟩⟩,⟨⟨(R Z543 u76 76),Z4084,Z7615,(R Z543 u76 76)⟩,⟨(R Z1391 u92 92),(R Z4859 u76 76),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2186,Z5382,Z2186,Z2186⟩,⟨Z2884,Z6422,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z723 7),(R Z4362 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u79 79),(R Z5027 u124 124),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5508 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,(R Z6807 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z6859,(R u1 Z14 1)⟩,⟨(R (R Z809 u76 76) u79 79),(R Z4447 u114 114),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),Z5073,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),(R Z5595 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z194,Z3651,Z7038,Z194⟩,⟨Z980,(R Z4684 u114 114),Z980,Z980⟩,⟨(R Z1894 u53 53),Z5201,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2564,(R Z5711 u114 114),Z2564,Z2564⟩⟩,⟨⟨(R u1 Z389 1),Z3883,Z7295,(R u1 Z389 1)⟩,⟨Z1204,(R Z4794 u76 76),Z1204,Z1204⟩,⟨Z2058,(R Z5321 u114 114),Z2058,Z2058⟩,⟨(R (R Z2717 u100 100) u124 124),Z5958,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z615,Z4187,(R Z7728 u88 88),Z615⟩,⟨(R u28 Z1412 28),(R (R Z4889 u76 76) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2226,(R Z5415 u124 124),Z2226,Z2226⟩,⟨(R u121 Z2955 121),Z6694,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z6885,(R u65 Z30 65)⟩,⟨Z859,(R Z4482 u100 100),Z859,Z859⟩,⟨(R (R Z1759 u100 100) u114 114),Z5102,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2425,(R Z5632 u114 114),Z2425,Z2425⟩⟩,⟨⟨Z288,Z3716,Z7103,Z288⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4736 u76 76),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1928,Z5222,Z1928,Z1928⟩,⟨Z2642,Z5753,Z2642,Z2642⟩⟩,⟨⟨Z456,(R Z3996 u76 76),Z7419,Z456⟩,⟨(R u121 Z1279 121),(R (R Z4824 u76 76) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5347,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6114,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z657,Z4264,Z7808,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4931 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2245,(R Z5443 u100 100),Z2245,Z2245⟩,⟨(R u57 Z3031 57),Z6741,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z6911,(R u65 Z64 65)⟩,⟨(R Z914 u114 114),Z4544,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1791,(R Z5135 u100 100),Z1791,Z1791⟩,⟨(R Z2452 u79 79),(R (R Z5661 u100 100) u124 124),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u7 Z314 7),Z3775,Z7166,(R u7 Z314 7)⟩,⟨Z1079,(R Z4758 u76 76),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R Z5251 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2662,(R Z5802 u114 114),Z2662,Z2662⟩⟩,⟨⟨Z493,(R (R Z4028 u76 76) u114 114),(R Z7518 u88 88),Z493⟩,⟨Z1355,(R (R Z4842 u76 76) u100 100),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),Z5366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2859,Z6326,Z2859,Z2859⟩⟩,⟨⟨(R Z701 u94 94),Z4316,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1581,(R Z4989 u124 124),Z1581,Z1581⟩,⟨Z2261,(R Z5471 u124 124),Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),Z6775,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3595,Z6942,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4618,Z958,Z958⟩,⟨Z1825,(R Z5176 u124 124),Z1825,Z1825⟩,⟨Z2493,(R Z5684 u100 100),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z337 7),Z3837,Z7262,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4777 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5283 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2678,(R Z5837 u124 124),Z2678,Z2678⟩⟩,⟨⟨Z551,Z4126,Z7628,Z551⟩,⟨(R u28 Z1396 28),(R Z4865 u76 76),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2194,(R Z5388 u124 124),Z2194,Z2194⟩,⟨(R u54 Z2894 54),(R Z6510 u88 88),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z771,Z4372,Z771,Z771⟩,⟨(R u28 Z1612 28),(R (R Z5045 u114 114) u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2323,(R Z5521 u100 100),Z2323,Z2323⟩,⟨Z3328,Z6815,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z6865,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4452,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5078,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),(R Z5602 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,Z7050,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z4700,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1899,Z5207,Z1899,Z1899⟩,⟨(R u54 Z2579 54),(R Z5726 u114 114),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u65 Z418 65),Z3955,Z7303,(R u65 Z418 65)⟩,⟨Z1208,(R Z4799 u76 76),Z1208,Z1208⟩,⟨Z2071,Z5326,Z2071,Z2071⟩,⟨(R u117 Z2761 117),Z5994,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z631,Z4204,Z7771,Z631⟩,⟨(R u28 Z1419 28),(R (R Z4896 u76 76) u124 124),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2233,(R Z5425 u114 114),Z2233,Z2233⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z6889,(R u65 Z34 65)⟩,⟨Z879,(R (R Z4490 u100 100) u114 114),Z879,Z879⟩,⟨(R Z1763 u114 114),Z5120,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2429,(R (R Z5641 u114 114) u124 124),Z2429,Z2429⟩⟩,⟨⟨Z293,Z3737,(R Z7127 u88 88),Z293⟩,⟨Z1023,(R Z4742 u76 76),Z1023,Z1023⟩,⟨Z1937,Z5234,Z1937,Z1937⟩,⟨Z2646,(R Z5772 u124 124),Z2646,Z2646⟩⟩,⟨⟨Z473,(R (R Z4004 u76 76) u100 100),Z7464,Z473⟩,⟨(R u28 Z1291 28),(R Z4828 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2119 121),(R Z5352 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2847 u53 53),Z6138,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4276,Z7823,(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z4940 u100 100),Z1554,Z1554⟩,⟨Z2249,(R Z5447 u100 100),Z2249,Z2249⟩,⟨(R u121 Z3057 121),Z6752,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,Z6917,(R u65 Z68 65)⟩,⟨Z921,Z4562,Z921,Z921⟩,⟨Z1808,Z5141,Z1808,Z1808⟩,⟨Z2461,(R (R Z5666 u100 100) u114 114),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z318 71),Z3795,Z7198,(R u71 Z318 71)⟩,⟨Z1088,(R Z4765 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R (R Z5256 u100 100) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2666,(R Z5809 u124 124),Z2666,Z2666⟩⟩,⟨⟨Z514,(R (R Z4042 u76 76) u124 124),(R Z7584 u88 88),Z514⟩,⟨Z1381,(R (R (R Z4847 u76 76) u100 100) u124 124),Z1381,Z1381⟩,⟨Z2169,Z5372,Z2169,Z2169⟩,⟨(R u117 Z2864 117),(R Z6358 u88 88),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4322 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,(R (R Z5000 u100 100) u124 124),Z1588,Z1588⟩,⟨(R (R Z2290 u76 76) u100 100),Z5491,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3255,Z6788,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z161,Z3610,Z6978,Z161⟩,⟨Z968,(R Z4642 u124 124),Z968,Z968⟩,⟨Z1829,Z5184,Z1829,Z1829⟩,⟨(R Z2503 u128 128),(R Z5690 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3859,Z7267,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z4782 u76 76) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5300 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2682,(R Z5842 u114 114),Z2682,Z2682⟩⟩,⟨⟨Z555,(R Z4142 u100 100),Z7683,Z555⟩,⟨(R u28 Z1400 28),(R Z4869 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2207,(R Z5395 u124 124),Z2207,Z2207⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6578,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z779,Z4396,Z779,Z779⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5056 u124 124),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2334,(R Z5536 u114 114),Z2334,Z2334⟩,⟨Z3353,(R Z6831 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,Z6870,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4462 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5087,Z1723,Z1723⟩,⟨Z2403,(R Z5615 u124 124),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3694,Z7060,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z988 28),Z4706,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u117 Z1905 117),Z5211,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2619,(R Z5736 u124 124),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z427 65),(R Z3980 u76 76),Z7375,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z4803 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u100 100),Z5337,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6010,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4232 u114 114),Z7778,(R Z646 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z4904,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2237,Z5433,Z2237,Z2237⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6725,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z6894,(R u1 Z38 1)⟩,⟨Z892,(R Z4504 u100 100),Z892,Z892⟩,⟨Z1771,(R Z5125 u124 124),Z1771,Z1771⟩,⟨Z2435,(R Z5652 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z297,Z3754,Z7148,Z297⟩,⟨(R u117 Z1053 117),(R (R Z4749 u76 76) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,Z5242,Z1955,Z1955⟩,⟨Z2652,(R Z5781 u124 124),Z2652,Z2652⟩⟩,⟨⟨Z485,(R Z4014 u76 76),Z7483,Z485⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4833 u76 76),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2126 121),(R Z5356 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2851 u53 53),Z6154,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z682,(R Z4290 u114 114),Z7830,Z682⟩,⟨Z1566,(R Z4950 u124 124),Z1566,Z1566⟩,⟨Z2253,(R Z5453 u100 100),Z2253,Z2253⟩,⟨(R Z3069 u124 124),Z6757,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3570,Z6924,Z87⟩,⟨Z940,(R Z4582 u124 124),Z940,Z940⟩,⟨(R Z1816 u100 100),(R Z5151 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5672 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3821,Z7223,(R u71 Z325 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4769 u76 76),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5262 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2670,(R Z5816 u124 124),Z2670,Z2670⟩⟩,⟨⟨Z519,Z4058,Z7607,Z519⟩,⟨Z1387,(R (R Z4853 u76 76) u114 114),Z1387,Z1387⟩,⟨Z2177,(R Z5376 u114 114),Z2177,Z2177⟩,⟨Z2876,Z6398,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z716 7),Z4342,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,(R Z5015 u114 114),Z1597,Z1597⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5498 u114 114),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6793,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3620,(R Z6990 u88 88),Z165⟩,⟨(R u28 Z972 28),(R Z4652 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1833,Z5193,Z1833,Z1833⟩,⟨Z2507,(R (R Z5695 u100 100) u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z361 71),Z3863,Z7274,(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z4786 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z5310 u124 124),Z2041,Z2041⟩,⟨Z2686,(R Z5854 u114 114),Z2686,Z2686⟩⟩,⟨⟨(R u28 Z560 28),Z4158,(R Z7708 u88 88),(R u28 Z560 28)⟩,⟨(R u28 Z1404 28),(R Z4876 u76 76),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2213,(R Z5401 u124 124),Z2213,Z2213⟩,⟨(R u57 Z2941 57),Z6614,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z798,(R Z4422 u100 100),Z798,Z798⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5060,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2345 u125 125),(R Z5579 u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,Z6856,(R u1 Z7 1)⟩,⟨(R (R Z806 u76 76) u79 79),Z4438,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1689 65),Z5066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),(R Z5591 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z190 u100 100),Z3645,Z7031,(R Z190 u100 100)⟩,⟨Z977,(R Z4674 u114 114),Z977,Z977⟩,⟨Z1838,Z5198,Z1838,Z1838⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5705 u100 100) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3880,Z7287,(R u71 Z369 71)⟩,⟨(R Z1177 u88 88),(R Z4791 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2053,Z5317,Z2053,Z2053⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5866 u124 124),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u28 Z566 28),Z4177,(R Z7723 u88 88),(R u28 Z566 28)⟩,⟨(R u28 Z1409 28),(R Z4886 u76 76),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2223,(R Z5407 u114 114),Z2223,Z2223⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z6880,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4470 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z5099,Z1735,Z1735⟩,⟨Z2408,(R Z5623 u124 124),Z2408,Z2408⟩⟩,⟨⟨Z285,Z3712,Z7074,Z285⟩,⟨Z1006,(R Z4733 u76 76),Z1006,Z1006⟩,⟨Z1919,Z5219,Z1919,Z1919⟩,⟨Z2635,(R Z5750 u124 124),Z2635,Z2635⟩⟩,⟨⟨Z440,(R Z3990 u76 76),Z7392,Z440⟩,⟨(R u121 Z1274 121),(R Z4812 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5343,Z2083,Z2083⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6078,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z652,Z4254,Z7798,Z652⟩,⟨Z1487,Z4921,Z1487,Z1487⟩,⟨Z2242,Z5440,Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z6733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z6899,(R u1 Z45 1)⟩,⟨Z907,(R Z4532 u114 114),Z907,Z907⟩,⟨Z1788,(R Z5131 u100 100),Z1788,Z1788⟩,⟨(R Z2449 u79 79),(R (R Z5657 u100 100) u114 114),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z306 7),Z3762,Z7158,(R u7 Z306 7)⟩,⟨Z1070,(R Z4755 u76 76),Z1070,Z1070⟩,⟨(R Z1973 u118 118),(R Z5248 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2659,Z5795,Z2659,Z2659⟩⟩,⟨⟨(R Z490 u76 76),(R Z4023 u76 76),Z7499,(R Z490 u76 76)⟩,⟨(R u28 Z1346 28),(R (R Z4839 u76 76) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2151,(R Z5362 u100 100),Z2151,Z2151⟩,⟨Z2856,(R Z6306 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z693,(R Z4306 u124 124),Z7849,Z693⟩,⟨Z1578,(R Z4964 u124 124),Z1578,Z1578⟩,⟨Z2258,Z5463,Z2258,Z2258⟩,⟨Z3211,Z6764,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,Z6937,(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4603,Z948,Z948⟩,⟨Z1822,(R Z5163 u124 124),Z1822,Z1822⟩,⟨Z2487,(R Z5679 u100 100),Z2487,Z2487⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3830,(R Z7244 u88 88),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1132 7),(R Z4774 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5275 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2675,(R Z5827 u114 114),Z2675,Z2675⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4103,Z7623,(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1392 u92 92),(R Z4860 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2187,Z5383,Z2187,Z2187⟩,⟨Z2885,Z6426,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z725 7),(R Z4364 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u79 79),(R Z5030 u114 114),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5509 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z6860,(R u1 Z15 1)⟩,⟨Z811,(R Z4448 u114 114),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5075,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),(R (R Z5596 u100 100) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,Z7041,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z4686 u114 114) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1895 u53 53),(R Z5202 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u54 Z2566 54),(R Z5715 u124 124),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,Z7298,(R u1 Z398 1)⟩,⟨Z1205,(R Z4796 u76 76),Z1205,Z1205⟩,⟨Z2059,Z5322,Z2059,Z2059⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z5970,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z620,Z4192,(R Z7729 u88 88),Z620⟩,⟨(R u28 Z1413 28),(R (R Z4891 u76 76) u114 114),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2228,(R Z5417 u124 124),Z2228,Z2228⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z6886,(R u65 Z31 65)⟩,⟨Z864,(R Z4484 u100 100),Z864,Z864⟩,⟨(R Z1760 u100 100),(R Z5113 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2426,(R Z5636 u124 124),Z2426,Z2426⟩⟩,⟨⟨Z289,Z3722,Z7114,Z289⟩,⟨(R Z1019 u88 88),(R Z4738 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u54 Z1930 54),(R Z5223 u100 100),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2643,Z5754,Z2643,Z2643⟩⟩,⟨⟨Z458,(R Z3998 u76 76),(R Z7440 u88 88),Z458⟩,⟨(R u121 Z1280 121),(R Z4825 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z5349,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u54 (R Z2795 u53 53) 54),Z6118,(R u54 (R Z2795 u53 53) 54),(R u54 (R Z2795 u53 53) 54)⟩⟩,⟨⟨Z663,(R Z4266 u100 100),Z7810,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4935 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2246,(R Z5444 u100 100),Z2246,Z2246⟩,⟨(R u57 Z3032 57),Z6743,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z6912,(R u65 Z65 65)⟩,⟨(R Z915 u114 114),(R Z4546 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1802,(R (R Z5136 u100 100) u124 124),Z1802,Z1802⟩,⟨(R Z2453 u79 79),(R Z5662 u100 100),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 Z315 7),Z3776,Z7167,(R u7 Z315 7)⟩,⟨(R u54 Z1080 54),(R Z4759 u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,(R (R Z5252 u100 100) u114 114),Z1977,Z1977⟩,⟨Z2663,(R Z5804 u114 114),Z2663,Z2663⟩⟩,⟨⟨Z499,(R Z4031 u76 76),(R Z7520 u88 88),Z499⟩,⟨Z1358,(R (R (R Z4843 u76 76) u100 100) u114 114),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5367 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2860,Z6330,Z2860,Z2860⟩⟩,⟨⟨(R Z702 u94 94),Z4318,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1583,(R Z4994 u100 100),Z1583,Z1583⟩,⟨Z2262,Z5478,Z2262,Z2262⟩,⟨(R (R Z3234 u61 61) u64 64),Z6784,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6955,Z141⟩,⟨Z964,Z4619,Z964,Z964⟩,⟨Z1826,(R Z5178 u114 114),Z1826,Z1826⟩,⟨Z2495,(R (R Z5685 u100 100) u124 124),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z338 7),Z3840,Z7264,(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z4778 u76 76) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5286 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2679,(R Z5838 u114 114),Z2679,Z2679⟩⟩,⟨⟨(R u28 Z552 28),Z4130,(R Z7639 u88 88),(R u28 Z552 28)⟩,⟨(R u28 Z1397 28),(R (R Z4866 u76 76) u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2196,Z5389,Z2196,Z2196⟩,⟨Z2897,(R Z6530 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z773,(R Z4376 u100 100),Z773,Z773⟩,⟨Z1614,(R Z5046 u114 114),Z1614,Z1614⟩,⟨Z2325,(R (R Z5526 u100 100) u114 114),Z2325,Z2325⟩,⟨Z3337,Z6816,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,Z6866,(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4457,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5082 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,(R Z5606 u124 124),Z2396,Z2396⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3689,Z7056,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z985 28),(R Z4702 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u117 Z1900 117),Z5208,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2584 u58 58),(R Z5730 u124 124),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3974 u76 76),(R Z7345 u88 88),(R u65 Z421 65)⟩,⟨Z1235,(R Z4800 u76 76),Z1235,Z1235⟩,⟨Z2072,Z5327,Z2072,Z2072⟩,⟨(R u117 Z2764 117),Z5998,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z632,(R Z4208 u100 100),Z7772,Z632⟩,⟨Z1447,(R Z4897 u76 76),Z1447,Z1447⟩,⟨Z2234,Z5428,Z2234,Z2234⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z6890 u88 88),Z35⟩,⟨Z882,(R (R Z4492 u100 100) u114 114),Z882,Z882⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5121 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2430,(R Z5642 u114 114),Z2430,Z2430⟩⟩,⟨⟨Z294,Z3739,Z7145,Z294⟩,⟨Z1044,(R Z4743 u76 76),Z1044,Z1044⟩,⟨Z1951,(R Z5235 u100 100),Z1951,Z1951⟩,⟨Z2647,Z5773,Z2647,Z2647⟩⟩,⟨⟨Z476,(R Z4008 u76 76),Z7466,Z476⟩,⟨(R u28 Z1302 28),(R Z4829 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2121 121),(R Z5353 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2848 u53 53),Z6142,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4278,Z7825,(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,Z4944,Z1557,Z1557⟩,⟨Z2250,(R (R Z5448 u100 100) u114 114),Z2250,Z2250⟩,⟨(R u121 Z3058 121),(R Z6753 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z6920,(R u65 Z69 65)⟩,⟨Z926,Z4564,Z926,Z926⟩,⟨(R Z1813 u100 100),(R Z5142 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2463,(R Z5669 u100 100),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z3799,Z7199,(R u71 Z319 71)⟩,⟨(R u54 Z1089 54),(R (R Z4766 u76 76) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1987 7),Z5258,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2667,Z5810,Z2667,Z2667⟩⟩,⟨⟨Z515,(R (R Z4044 u76 76) u124 124),(R Z7586 u88 88),Z515⟩,⟨Z1384,(R (R Z4848 u76 76) u100 100),Z1384,Z1384⟩,⟨Z2171,Z5373,Z2171,Z2171⟩,⟨(R u117 Z2865 117),Z6374,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4323 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z5006 u114 114),Z1590,Z1590⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5492 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3256,Z6789,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z162,Z3611,Z6980,Z162⟩,⟨Z969,Z4645,Z969,Z969⟩,⟨Z1830,(R Z5185 u124 124),Z1830,Z1830⟩,⟨(R Z2504 u128 128),(R (R Z5691 u100 100) u124 124),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3860,Z7268,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4783 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z5301 u114 114) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2683,(R Z5845 u124 124),Z2683,Z2683⟩⟩,⟨⟨(R u28 Z556 28),(R Z4144 u100 100),(R Z7701 u88 88),(R u28 Z556 28)⟩,⟨(R u28 Z1401 28),(R (R Z4870 u76 76) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2209,Z5396,Z2209,Z2209⟩,⟨(R (R Z2929 u88 88) u128 128),Z6602,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z780,Z4403,Z780,Z780⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5057,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2336,Z5539,Z2336,Z2336⟩,⟨Z3355,(R Z6834 u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,Z6874,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4464 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5089,Z1724,Z1724⟩,⟨Z2404,Z5617,Z2404,Z2404⟩⟩,⟨⟨Z247,Z3696,Z7061,Z247⟩,⟨Z989,Z4707,Z989,Z989⟩,⟨Z1908,Z5212,Z1908,Z1908⟩,⟨Z2620,(R Z5740 u114 114),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z428 65),(R Z3982 u76 76),Z7379,(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z4807 u76 76) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u100 100),(R Z5338 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6026,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z647 u79 79),Z4235,Z7787,(R Z647 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4906,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2238,Z5434,Z2238,Z2238⟩,⟨Z3018,Z6726,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z6895,(R u1 Z39 1)⟩,⟨Z895,(R (R Z4506 u100 100) u124 124),Z895,Z895⟩,⟨Z1773,Z5126,Z1773,Z1773⟩,⟨Z2438,(R Z5653 u100 100),Z2438,Z2438⟩⟩,⟨⟨Z298,Z3756,Z7150,Z298⟩,⟨(R u117 Z1056 117),(R Z4750 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z5244,Z1961,Z1961⟩,⟨Z2655,(R Z5786 u124 124),Z2655,Z2655⟩⟩,⟨⟨Z486,(R Z4018 u76 76),Z7484,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4835 u76 76),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z5357 u100 100) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2852 117),Z6162,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z683,(R Z4292 u114 114),Z7837,Z683⟩,⟨Z1574,Z4951,Z1574,Z1574⟩,⟨Z2254,Z5454,Z2254,Z2254⟩,⟨(R u28 Z3091 28),Z6759,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3581,Z6925,(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z4584 u124 124),Z942,Z942⟩,⟨Z1817,(R Z5155 u124 124),Z1817,Z1817⟩,⟨(R Z2479 u64 64),(R Z5673 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3822,Z7224,(R u71 Z326 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4770 u76 76),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z5265,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2671,(R Z5817 u114 114),Z2671,Z2671⟩⟩,⟨⟨Z535,Z4060,Z7608,Z535⟩,⟨(R Z1388 u92 92),(R Z4856 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2180,Z5379,Z2180,Z2180⟩,⟨Z2878,(R Z6406 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),(R Z4346 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u79 79),Z5018,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2295,Z5500,Z2295,Z2295⟩,⟨(R (R Z3260 u125 125) u128 128),Z6794,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z166,Z3633,Z7005,Z166⟩,⟨Z973,Z4655,Z973,Z973⟩,⟨Z1834,Z5194,Z1834,Z1834⟩,⟨(R u57 Z2509 57),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3864,Z7275,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z4787 u76 76) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z5313,Z2042,Z2042⟩,⟨Z2689,(R (R Z5855 u114 114) u124 124),Z2689,Z2689⟩⟩,⟨⟨(R u28 Z562 28),Z4162,(R Z7709 u88 88),(R u28 Z562 28)⟩,⟨(R u28 Z1405 28),(R (R Z4877 u76 76) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2217,Z5402,Z2217,Z2217⟩,⟨(R u57 Z2945 57),Z6622,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z799,(R Z4423 u100 100),Z799,Z799⟩,⟨Z1659,(R Z5061 u100 100),Z1659,Z1659⟩,⟨(R Z2346 u125 125),(R Z5584 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,Z6849,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41180 ok41180)
