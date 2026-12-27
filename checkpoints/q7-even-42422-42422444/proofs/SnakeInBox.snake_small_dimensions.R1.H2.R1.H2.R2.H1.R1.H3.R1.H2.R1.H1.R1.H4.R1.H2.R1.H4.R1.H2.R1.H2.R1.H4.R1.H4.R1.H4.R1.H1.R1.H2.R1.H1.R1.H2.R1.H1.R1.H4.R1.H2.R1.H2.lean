import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s10488 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 136904298930391) (lf 954855485616947240) (lf 77978150488493595035746308)) (node (lf 117110136283269) (lf 66527500755045) (lf 9150548929844295155764) (lf 117110136283269)) (node (lf 1466531) (lf 134155586912434) (lf 1117018059967332416) (lf 1466531)) (node (lf 7449731147) (lf 98965375156276) (lf 891800691847495712) (lf 7449731147))) (node (node (lf 13221568645) (lf 630813) (lf 9150395803058917769260) (lf 13221568645)) (node (lf 87971467575444) (lf 136904835915945) (lf 8855473082258443518004) (lf 87971467575444)) (node (lf 991273) (lf 3211535) (lf 1080987063388209224) (lf 991273)) (node (lf 132506252353741) (lf 123154362794048) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1663115) (lf 123709957996704) (lf 1008905279020466228) (lf 1663115)) (node (lf 55528894341157) (lf 15906726093) (lf 126450682888256) (lf 55528894341157)) (node (lf 125908377182341) (lf 3391845) (lf 7231754255613330292744) (lf 125908377182341)) (node (lf 14430134419) (lf 8264952078723155656732) (lf 14430134419) (lf 14430134419))) (node (node (lf 11879456905) (lf 1603338648727339044) (lf 918833286070501428) (lf 11879456905)) (node (lf 129754184654988) (lf 16040943823) (lf 117653784674368) (lf 129754184654988)) (node (lf 1663051) (lf 3506545) (lf 7453367386077380771848) (lf 1663051)) (node (lf 48934106603593) (lf 8264916056523206393896) (lf 48934106603593) (lf 48934106603593)))) (node (node (node (lf 1597573) (lf 136354476007638) (lf 1026913080728617000) (lf 1597573)) (node (lf 5838725143) (lf 62129454243913) (lf 1053941275965472820) (lf 5838725143)) (node (lf 16376045746) (lf 2007221) (lf 1117021358502264896) (lf 16376045746)) (node (lf 16040730831) (lf 963869285364187188) (lf 8560226106682844512324) (lf 16040730831))) (node (node (lf 188423) (lf 15101321423) (lf 1008900880973955116) (lf 188423)) (node (lf 6509830173) (lf 1117024664621465828) (lf 9150666023434607001652) (lf 6509830173)) (node (lf 13624713411) (lf 3522881) (lf 954875277229064268) (lf 13624713411)) (node (lf 1080987069898670284) (lf 136348770959424) (lf 1080987069898670284) (lf 1080987069898670284))) (node (node (lf 112711552966797) (lf 7181492323) (lf 1080962874132135988) (lf 112711552966797)) (node (lf 96768366002312) (lf 16175177901) (lf 954875276826345536) (lf 96768366002312)) (node (lf 127008023044291) (lf 3539301) (lf 5903624711100845686792) (lf 127008023044291)) (node (lf 1098997070630109332) (lf 954848888547180572) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 14027202705) (lf 1099005867797004484) (lf 7896161325630509187124) (lf 14027202705)) (node (lf 62125695672361) (lf 1657386792662138928) (lf 1080981565829988416) (lf 62125695672361)) (node (lf 129206375243971) (lf 3408249) (lf 7453160222693544607756) (lf 129206375243971)) (node (lf 66526963769431) (lf 7822230227550390878248) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 1335435) (lf 745557) (lf 1008898681950765096) (lf 1335435)) (node (lf 270359) (lf 66527500738633) (lf 8486511179185817124916) (lf 270359)) (node (lf 11946737814) (lf 2039929) (lf 1035944469373550664) (lf 11946737814)) (node (lf 14966972615) (lf 1035926879402246196) (lf 14966972615) (lf 14966972615))) (node (node (lf 1630343) (lf 6510338129) (lf 98960341942324) (lf 1630343)) (node (lf 15033704604) (lf 1630361895557480490) (lf 123151745286202) (lf 15033704604)) (node (lf 55530505183301) (lf 3490133) (lf 9150548947436481200212) (lf 55530505183301)) (node (lf 1728595) (lf 123154631229530) (lf 1728595) (lf 1728595))) (node (node (lf 1187975) (lf 15369789603) (lf 98962086887476) (lf 1187975)) (node (lf 58827831877675) (lf 1957999) (lf 963886874261880896) (lf 58827831877675)) (node (lf 1035945575865442438) (lf 3457383) (lf 5903633718300100444168) (lf 1035945575865442438)) (node (lf 103367511405016791359471638) (lf 1116978477548437532) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 1220629) (lf 108203214755541699262988326) (lf 8486457135990288580660) (lf 1220629)) (node (lf 132503030833297) (lf 1085498367919587504) (lf 126450683035712) (lf 132503030833297)) (node (lf 44535388921869) (lf 3219847) (lf 7674728321559367811092) (lf 44535388921869)) (node (lf 53332287332425) (lf 8412526037910170271784) (lf 53332287332425) (lf 53332287332425)))) (node (node (node (lf 1597603) (lf 794701) (lf 810742495222071340) (lf 1597603)) (node (lf 270345) (lf 66527500509225) (lf 8634103146174271488052) (lf 270345)) (node (lf 8120606761) (lf 1999084) (lf 126450683035720) (lf 8120606761)) (node (lf 53331750395977) (lf 1116991672695062580) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 614411) (lf 123710025113761) (lf 918833285130879028) (lf 614411)) (node (lf 15235113123) (lf 1062978719843958954) (lf 117653516124224) (lf 15235113123)) (node (lf 125907840311491) (lf 3178845) (lf 9150593984532266614870) (lf 125907840311491)) (node (lf 14430150867) (lf 810733699129049116) (lf 14430150867) (lf 14430150867))) (node (node (lf 113259362467974) (lf 15772442819) (lf 1053941275965325364) (lf 113259362467974)) (node (lf 128654337392778) (lf 16175194347) (lf 1035944469373550656) (lf 128654337392778)) (node (lf 44535120437257) (lf 3375473) (lf 7231844327605877866504) (lf 44535120437257)) (node (lf 999917878962176150) (lf 1053928081825792028) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 117108525670547) (lf 1071984270166769830) (lf 963869282344288308) (lf 117108525670547)) (node (lf 131953275011216) (lf 811091) (lf 1035951066443415616) (lf 131953275011216)) (node (lf 1062963875027697860) (lf 954848892238331932) (lf 7453367393773962166294) (lf 1062963875027697860)) (node (lf 8120967257) (lf 9150395800859894513704) (lf 8120967257) (lf 8120967257))))) (node (node (node (node (lf 1106053) (lf 136904298930389) (lf 963862685005905960) (lf 1106053)) (node (lf 810733704834072708) (lf 57731273498697) (lf 1008905279020679220) (lf 810733704834072708)) (node (lf 1466515) (lf 2040053) (lf 1053968763756265536) (lf 1466515)) (node (lf 14027448523) (lf 98965106786356) (lf 8560262115688654241824) (lf 14027448523))) (node (node (lf 10000375941) (lf 12839366270349736509468) (lf 94562832351276) (lf 10000375941)) (node (lf 87971467575436) (lf 132506789388457) (lf 9150620987438333214772) (lf 87971467575436)) (node (lf 172627285327898) (lf 3522861) (lf 1117015860944044104) (lf 172627285327898)) (node (lf 123709085556881) (lf 125353386082368) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 95118293082253) (lf 123709555343520) (lf 1026919677798383668) (lf 95118293082253)) (node (lf 1368103) (lf 15906726061) (lf 128649974579264) (lf 1368103)) (node (lf 954875284410613892) (lf 3424613) (lf 7453115184498247565320) (lf 954875284410613892)) (node (lf 1744981) (lf 8633886960198017777692) (lf 1744981) (lf 1744981))) (node (node (lf 14026940553) (lf 1603338648727093284) (lf 8265060178308352278580) (lf 14026940553)) (node (lf 1450033) (lf 16040911055) (lf 1008923970718318656) (lf 1450033)) (node (lf 99739700883462732043010058) (lf 3539313) (lf 7674728314962298044424) (lf 99739700883462732043010058)) (node (lf 66526426882133) (lf 810740296198815784) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 1204359) (lf 6376087627) (lf 1035920280117575720) (lf 1204359)) (node (lf 14429642899) (lf 66527500755017) (lf 1080962874132348980) (lf 14429642899)) (node (lf 134152566751380) (lf 8121147495) (lf 1117024657037197376) (lf 134152566751380)) (node (lf 13893198023) (lf 1008905281637974068) (lf 8560262135479863541828) (lf 13893198023))) (node (node (lf 1122439) (lf 14967038159) (lf 1116987273641459756) (lf 1122439)) (node (lf 6510092321) (lf 1117020816129425576) (lf 4832362554) (lf 6510092321)) (node (lf 13624729795) (lf 3547567) (lf 8265096220299510841420) (lf 13624729795)) (node (lf 1080978823360118928) (lf 112159514787912) (lf 1080978823360118928) (lf 1080978823360118928))) (node (node (lf 7527046280383705464964) (lf 15504023779) (lf 1116991671687970868) (lf 7527046280383705464964)) (node (lf 127555161366694) (lf 15906676941) (lf 112156226453568) (lf 127555161366694)) (node (lf 963883583311200390) (lf 3359079) (lf 7231790284410349322248) (lf 963883583311200390)) (node (lf 1098995421161226388) (lf 963856087936139292) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 10134659219) (lf 1099008067021611204) (lf 954862083089530932) (lf 10134659219)) (node (lf 62126769446957) (lf 1657386792259289136) (lf 1117010363385823296) (lf 62126769446957)) (node (lf 1053955576194228362) (lf 3449251) (lf 7674521151578461880332) (lf 1053955576194228362)) (node (lf 6510288983) (lf 7896017203845363302440) (lf 6510288983) (lf 6510288983)))) (node (node (node (lf 1597579) (lf 745549) (lf 1026913080728682536) (lf 1597579)) (node (lf 188425) (lf 66527500738601) (lf 8634085131775761973300) (lf 188425)) (node (lf 532533) (lf 1693419988264484952) (lf 1008923970718318664) (lf 532533)) (node (lf 16040714439) (lf 1053941277911760948) (lf 16040714439) (lf 16040714439))) (node (node (lf 4899282953) (lf 12986944728738332016672) (lf 1008905279020417076) (lf 4899282953)) (node (lf 15033704592) (lf 1071986469458690250) (lf 136347495432250) (lf 15033704592)) (node (lf 55531042054213) (lf 3359063) (lf 1008922871206723668) (lf 55531042054213)) (node (lf 5839167571) (lf 1117015861950873696) (lf 5839167571) (lf 5839167571))) (node (node (lf 1695889) (lf 15772475619) (lf 1008905279020531764) (lf 1695889)) (node (lf 58827831861283) (lf 62129856929895) (lf 116554273030208) (lf 58827831861283)) (node (lf 44535120453701) (lf 3506535) (lf 7231799291609604079624) (lf 44535120453701)) (node (lf 103367511432038939215052822) (lf 85767947354140) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 3557007381) (lf 131407143526599) (lf 8634031088580233429044) (lf 3557007381)) (node (lf 132503030800529) (lf 1085498367919390896) (lf 131948912263232) (lf 132503030800529)) (node (lf 42336231399437) (lf 3416479) (lf 7674737328758622568468) (lf 42336231399437)) (node (lf 66526963769429) (lf 8486313014205142695976) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 7158066364012550996100) (lf 794653) (lf 7822230229749414133804) (lf 7158066364012550996100)) (node (lf 10403070090) (lf 132506789404901) (lf 8855464075059188760628) (lf 10403070090)) (node (lf 991285) (lf 1949918) (lf 136347495645256) (lf 991285)) (node (lf 62128917192777) (lf 1116991672963498036) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1155211) (lf 123709622460577) (lf 954862082686713908) (lf 1155211)) (node (lf 29140078370853) (lf 1071985919098699946) (lf 6040387648) (lf 29140078370853)) (node (lf 125908377182403) (lf 3490145) (lf 8855473106447699329120) (lf 125908377182403)) (node (lf 14295916739) (lf 7527082315773431414812) (lf 14295916739) (lf 14295916739))) (node (node (lf 9731940489) (lf 15772442787) (lf 1080962874132201524) (lf 9731940489)) (node (lf 1351106279510458404) (lf 16175194343) (lf 1053958868151468096) (lf 1351106279510458404)) (node (lf 99135754527527676485877828) (lf 3441009) (lf 7305631303900850290696) (lf 99135754527527676485877828)) (node (lf 999917328870719638) (lf 1116978477548503068) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 117110136283283) (lf 1071983720075411622) (lf 8265105214304626065460) (lf 117110136283283)) (node (lf 1466419) (lf 1666396739890462770) (lf 1080987063388209216) (lf 1466419)) (node (lf 1062963875027697804) (lf 810740300963545128) (lf 7674728322658879438870) (lf 1062963875027697804)) (node (lf 8120901705) (lf 92363809046568) (lf 8120901705) (lf 8120901705))))) (node (node (node (node (lf 1138821) (lf 123159866687700) (lf 92365017055272) (lf 1138821)) (node (lf 954862087049461892) (lf 57731273498665) (lf 1026919677798596660) (lf 954862087049461892)) (node (lf 1482805) (lf 2007269) (lf 1080990361923141696) (lf 1482805)) (node (lf 14027448519) (lf 954862086109429812) (lf 936845484885409828) (lf 14027448519))) (node (node (lf 13221601413) (lf 1826911) (lf 954857684640202796) (lf 13221601413)) (node (lf 86321998758028) (lf 136904835899561) (lf 8855491096656953032756) (lf 86321998758028)) (node (lf 175926222913568) (lf 3473717) (lf 1117018059967332424) (lf 175926222913568)) (node (lf 132505178579089) (lf 131950455947328) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 112710479126669) (lf 6913040483) (lf 1035926877187342388) (lf 112710479126669)) (node (lf 11342766243) (lf 16175177957) (lf 131948912115776) (lf 11342766243)) (node (lf 1026937276495052932) (lf 3457381) (lf 7674476113383164837896) (lf 1026937276495052932)) (node (lf 12544182333624451366932) (lf 9150395794262824747036) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 11879587985) (lf 130307497681093) (lf 8633995059783214399540) (lf 11879587985)) (node (lf 62126769446959) (lf 1080995317913796814) (lf 1035945568885194816) (lf 62126769446959)) (node (lf 113813212455107) (lf 3359091) (lf 7674755336560062316552) (lf 113813212455107)) (node (lf 5973401685) (lf 810740296735686696) (lf 5973401685) (lf 5973401685)))) (node (node (node (lf 1597575) (lf 6107521051) (lf 1080956277062369320) (lf 1597575)) (node (lf 117657878806662) (lf 66528037642341) (lf 1116991671688183860) (lf 117657878806662)) (node (lf 1466519) (lf 8121147479) (lf 1117004865827602504) (lf 1466519)) (node (lf 14966972619) (lf 1008905279020367883) (lf 8560262136579375169606) (lf 14966972619))) (node (node (lf 1237127) (lf 123160269340878) (lf 1008900880974020652) (lf 1237127)) (node (lf 123705863938193) (lf 1630363545429098570) (lf 116553870213178) (lf 123705863938193)) (node (lf 1613893) (lf 3490121) (lf 1008918473160212556) (lf 1613893)) (node (lf 1080987069898670224) (lf 112159514902604) (lf 1080987069898670224) (lf 1080987069898670224))) (node (node (lf 81605370723245044590002182) (lf 15772459235) (lf 954862082686779444) (lf 81605370723245044590002182)) (node (lf 127554691580040) (lf 15906676909) (lf 1008918473160097856) (lf 127554691580040)) (node (lf 1035941177349128326) (lf 3408231) (lf 7305577260705321746440) (lf 1035941177349128326)) (node (lf 1098997070629994644) (lf 85767947288604) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 10403094675) (lf 108203214782563847118798918) (lf 8265096207105371308084) (lf 10403094675)) (node (lf 97318390276241) (lf 132507057856721) (lf 123151745499200) (lf 97318390276241)) (node (lf 1053955576127045770) (lf 3473785) (lf 5903633724897170210836) (lf 1053955576127045770)) (node (lf 66526426882121) (lf 810740297943646248) (lf 66526426882121) (lf 66526426882121)))) (node (node (node (lf 1335443) (lf 745501) (lf 8412724196293774934056) (lf 1335443)) (node (lf 270357) (lf 66528037642313) (lf 8855446060660679245876) (lf 270357)) (node (lf 8120705077) (lf 16712106216) (lf 1117010363385823304) (lf 8120705077)) (node (lf 1712209) (lf 1053941278180196404) (lf 1712209) (lf 1712209))) (node (node (lf 79174032212100) (lf 123710025179345) (lf 1116991671687921716) (lf 79174032212100)) (node (lf 11476983971) (lf 1071986469458690218) (lf 112155286896704) (lf 11476983971)) (node (lf 55530236715013) (lf 3408215) (lf 1035944469373599828) (lf 55530236715013)) (node (lf 6107619411) (lf 756690504137375772) (lf 6107619411) (lf 6107619411))) (node (node (lf 1695883) (lf 15504007363) (lf 1026919677798449204) (lf 1695883)) (node (lf 94569476931722) (lf 62129856929871) (lf 1008922871206674496) (lf 94569476931722)) (node (lf 40136939708425) (lf 3391851) (lf 7305586267904576503816) (lf 40136939708425)) (node (lf 122609976533143) (lf 1008892084880998428) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 5704491029) (lf 1071984270166999206) (lf 8855392017465150701620) (lf 5704491029)) (node (lf 97318323159184) (lf 1085497268139327664) (lf 136347495645248) (lf 97318323159184)) (node (lf 44535388872717) (lf 3383707) (lf 7674566193072293806102) (lf 44535388872717)) (node (lf 66526426865737) (lf 8633886966795087544360) (lf 66526426865737) (lf 66526426865737)))) (node (node (node (lf 9463472261) (lf 696397) (lf 810742496966901804) (lf 9463472261)) (node (lf 1286173) (lf 136905372803303) (lf 9150611980239078457396) (lf 1286173)) (node (lf 532521) (lf 3195139) (lf 1035951066443415624) (lf 532521)) (node (lf 62127843385361) (lf 9060286528) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 1269899) (lf 123709958062288) (lf 963869282075672628) (lf 1269899)) (node (lf 55528357437477) (lf 16175177963) (lf 123151745351744) (lf 55528357437477)) (node (lf 117111747289221) (lf 3514795) (lf 1103509465208782916) (lf 117111747289221)) (node (lf 14295916691) (lf 7822230220953321111580) (lf 14295916691) (lf 14295916691))) (node (node (lf 10805715085) (lf 1876069) (lf 1116991671688036404) (lf 10805715085)) (node (lf 1062946280693907596) (lf 16175194319) (lf 1080980466318344256) (lf 1062946280693907596)) (node (lf 99135754527523827993837576) (lf 3457393) (lf 7674566185375712411656) (lf 99135754527523827993837576)) (node (lf 1777753) (lf 774711499179786280) (lf 1777753) (lf 1777753))) (node (node (lf 117108525670533) (lf 1908841) (lf 8634040095779488186420) (lf 117108525670533)) (node (lf 3959857203) (lf 1859795) (lf 1117015860944044096) (lf 3959857203)) (node (lf 1062962225558880396) (lf 92368036954152) (lf 7674737329858134196246) (lf 1062962225558880396)) (node (lf 123709622509781) (lf 92363809095720) (lf 123709622509781) (lf 123709622509781))))) (node (node (node (node (lf 1204357) (lf 136354006221012) (lf 1008898681950699560) (lf 1204357)) (node (lf 5838659603) (lf 66528037642343) (lf 1035926877187555380) (lf 5838659603)) (node (lf 1387137825643986964) (lf 2007253) (lf 1117019159478976576) (lf 1387137825643986964)) (node (lf 14966989007) (lf 954862086377865268) (lf 7453376415266868084784) (lf 14966989007))) (node (node (lf 13221666949) (lf 15101321431) (lf 94564040310828) (lf 13221666949)) (node (lf 87971467526284) (lf 136905372803241) (lf 9150639001836842729524) (lf 87971467526284)) (node (lf 13356277955) (lf 3391803) (lf 1117024657037197384) (lf 13356277955)) (node (lf 132506252353681) (lf 136348502523968) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 112711552868493) (lf 7181475939) (lf 1053941275965259828) (lf 112711552868493)) (node (lf 15503532199) (lf 16175177933) (lf 136347495497792) (lf 15503532199)) (node (lf 56630687899719) (lf 3506533) (lf 5534689829625983565832) (lf 56630687899719)) (node (lf 1098997070630109380) (lf 85766739329052) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 14027071633) (lf 1099008067021611234) (lf 9150503893848021368884) (lf 14027071633)) (node (lf 35737416605737) (lf 1657386792662138960) (lf 1053959967663112256) (lf 35737416605737)) (node (lf 129206509478091) (lf 3506547) (lf 7231799293808627335180) (lf 129206509478091)) (node (lf 53332287348809) (lf 7527082322370501181480) (lf 53332287348809) (lf 53332287348809)))) (node (node (node (lf 1204363) (lf 794715) (lf 1116985074618204200) (lf 1204363)) (node (lf 188437) (lf 62129454227529) (lf 8412724202890844700724) (lf 188437)) (node (lf 1368215) (lf 7986798679) (lf 116554273030216) (lf 1368215)) (node (lf 16040714443) (lf 1026919680147488820) (lf 8560262142076933308496) (lf 16040714443))) (node (node (lf 1368199) (lf 1843297) (lf 8412724198492798189612) (lf 1368199)) (node (lf 10805805200) (lf 1630363545429098538) (lf 6040322106) (lf 10805805200)) (node (lf 55530236715075) (lf 3162443) (lf 8265105231896812109908) (lf 55530236715075)) (node (lf 1080987069898653840) (lf 1008918476045942860) (lf 1080987069898653840) (lf 1080987069898653840))) (node (node (lf 1187979) (lf 15369789635) (lf 963869282075738164) (lf 1187979)) (node (lf 127555161366664) (lf 15906480301) (lf 1117004865827602496) (lf 127555161366664)) (node (lf 1035945575395639430) (lf 3424615) (lf 7674512142180183867400) (lf 1035945575395639430)) (node (lf 103367511432038939215151174) (lf 1008892084880932892) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 14161240211) (lf 108203214782563847118798886) (lf 8412670159695316156468) (lf 14161240211)) (node (lf 132503030833321) (lf 1085498367919587536) (lf 125351037190208) (lf 132503030833321)) (node (lf 44535388921925) (lf 3187075) (lf 7305793440084505690132) (lf 44535388921925)) (node (lf 8120901719) (lf 8264952085320225423400) (lf 8120901719) (lf 8120901719)))) (node (node (node (lf 1597587) (lf 794709) (lf 9150611973642008690728) (lf 1597587)) (node (lf 172041) (lf 66528037642281) (lf 9150593965840568942644) (lf 172041)) (node (lf 434217) (lf 16712106200) (lf 123151745499208) (lf 434217)) (node (lf 62127843434569) (lf 1080962875676033076) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 92368641532038) (lf 123710025179297) (lf 98960878862388) (lf 92368641532038)) (node (lf 12013887651) (lf 1071986469458493610) (lf 116553870278720) (lf 12013887651)) (node (lf 117111747289283) (lf 3490135) (lf 9150593983432754987092) (lf 117111747289283)) (node (lf 5839151171) (lf 774704902646890524) (lf 5839151171) (lf 5839151171))) (node (node (lf 1695879) (lf 15504007331) (lf 1035926877187407924) (lf 1695879)) (node (lf 128654404575370) (lf 62129856897071) (lf 1026937269984591936) (lf 128654404575370)) (node (lf 44535120453641) (lf 3441003) (lf 7674521149379438624776) (lf 44535120453641)) (node (lf 999917878962176198) (lf 1035913683047874588) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 5704687637) (lf 1044962122311188646) (lf 9150539922645040398388) (lf 5704687637)) (node (lf 131953275011240) (lf 974947) (lf 1026943867054456896) (lf 131953275011240)) (node (lf 130306155323533) (lf 810733704162213916) (lf 7305793441184017317910) (lf 130306155323533)) (node (lf 66526963769417) (lf 8855247895680004816936) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 10000343173) (lf 696349) (lf 8264952087519248678956) (lf 10000343173)) (node (lf 720662262378037388) (lf 132506789404841) (lf 8634112153373526245428) (lf 720662262378037388)) (node (lf 991297) (lf 3482023) (lf 1053965465221333064) (lf 991297)) (node (lf 123709085573325) (lf 116557292929088) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 1400971) (lf 123709958062240) (lf 98962086821940) (lf 1400971)) (node (lf 55528894308389) (lf 15906726117) (lf 125351037042752) (lf 55528894308389)) (node (lf 125907840311429) (lf 3375461) (lf 1103509466550960216) (lf 125907840311429)) (node (lf 14430134467) (lf 810733700873879580) (lf 14430134467) (lf 14430134467))) (node (node (lf 14026940557) (lf 1603338648727339076) (lf 7822338320538517733428) (lf 14026940557)) (node (lf 129753983303820) (lf 16040943847) (lf 1117009263874179136) (lf 129753983303820)) (node (lf 99135754527527676485877768) (lf 3482023) (lf 792708304429416456) (lf 99135754527527676485877768)) (node (lf 53332287348821) (lf 774711500924616744) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 117110136348821) (lf 62129454243941) (lf 8855401024664405458996) (lf 117110136348821)) (node (lf 1482931) (lf 1728691) (lf 1035953265466703936) (lf 1482931)) (node (lf 1062963875027648652) (lf 98965106720820) (lf 7674755344256643710998) (lf 1062963875027648652)) (node (lf 136903762043093) (lf 918826688061112360) (lf 136903762043093) (lf 136903762043093))))))
set_option maxRecDepth 524288 in
private def p10488 : Prog := (q (q (ReplayFast.packedGroup 6 0x85c23644c7841e14d2236c20f08d5104e0898454867712fc08e841284df11b41088482814b0cec1b0404b80960094052426981d60ba20fcc31506b107961b6833904dd078e125826880bb14b40f1404b8142029402e804a83c7078c10c820f0a51078e29582130a6507862a5845d0226131a0efc217042213b20c7c18f03be07e40f28530831f078c0f0818e83c714dc29741e183c607d4289418f8a46078429c418d831a063c18d45c584920b4c15745c3841e11420f7c1f903de11ea2ddc5c30b750a6614c8295052e0f9214cc3f70532116a22bc29508ad170e10c820f08c1170602780b300790bde27a8213099d064e18282f6829709dc13a81930295016e02d848887c3030405f83e08b7f044c27a425784ae0c022dec11f0b6916ee2318213090516e608f84448b6f1214107848e878316dc1e08215090516de107821b077d16d62da84cd042613b22dac20f0432132a2d8c59106250f7e06083de879f0f3410783ce85470a8c135425184a2099a221c11f08851356269820f09a9132610984c888bf11ac109845e87bb030405f83dc8b53047c22345a784220874230452d8422087410b852c8b37087c1e1413f84d6099c09f85a88adf0684177456d81e60162153c2a703150aae17980ef05550a36146829108b5142608985088acb04f42d34017808e05fa004c0170012021228ac515092d157607882f28ab70cc41a34557850e159a2a8c1150a091456107848c83830704180408b8382022c0ed41f3828e09b20f8c0e301c1077e0f881f303be14520b1c06302c5075e08f81d6870f0c1c1c3454d84fe16c215fc2a103150a1614280bd0b61093612682bf04cd0bfe17f81108a97047c08d843683ab075408841eb84ae006a037c06f013507960f281eb0a6f07bc29b4235846a08b22a4c5590aba054c2ad454582a6155a0b9c56502e615120e7c1cf04d90e861258266866b091412f42638182098a176c341066900c617680310316151c15383a106fa044c1cb819b07150e861d0819b0749151e1be837a80630df42cd402b806200ac04cc15702b215ba015c0310056025e2a681530a950256016802b012e026404a80910a8d02660168097005615440478548812f026404b80930ad90bb60c583030b6e0bb42da437d805e00b407f811086f716e41be811306f516e608e811706fd16d602885b48b6f015c02881ad0b6b02cc2bac02d005615d42ab80910ab915d604c80930ae9166e1ce83f982260e0a139c24b04ed07662cd814c83af047408983f8830b028c053806d01350436113834303fa076411e810d03720c1c0eb81c7030a09cc18045ab805a023400780588ad70b6c18d456786160c4a1c3c1b906010de60998377848e097a197c1310522097a156c247065e0ab21afc041007e0d7a192c3250ad605bc2b3432582e205cc2bd425b8402165a0ecc1b9044e07620bec041007e096c01d8013000a0b040be42f9857a0be203ac2c700e905f60a2817c86430c84192436783fa16aa03ac041007606840bd407386ce01d4039838686cf0ddc03b837885f3010401f8366807b00ec01e80a285ef0b1418c41cf85ee0be40e740b7816e02e41804151832605420bbc1930635017e0bb805e81bb011c06e45b3832205422d8c24504c116be18a833e8b3309142cc4357857a0c62197c25f065e0d5a2d6c2c505e9017e02f804a8b5706e40e445a984a2006a2d3c07d0395124e1b9824086eb0b7402c8373034e09021b9c0ad00b10cce0f7831280ff01fc199436f830e069c02c416b85860c62094c03b00ba0162026c16b025201321a7c2530565096e15f834e82db096c0b6436b85ba0c6a084c0ff021108e611c80b285730b0415c436785b20ada1b2c02d00b10d7e12982b880c3018401a4351858e0c621a7c24d05710d2e0c8814a85db0bb418c434586060c621a1c2270635058e00f8034807300e40b1433d86d60d3a197c36b06850cae1b7832e86530cac194432386560c8a19dc33d06750cde19e833686630cf4198432d867a0cb219cc35f06a10c861af834486130dd4184431586ea0d2a17dc36705f50c261b282fa84470ce4111404b8076012a133c30504cd036601f80d881ab00fc06a40b5807e02d20e4c30703910536018814c806f00ac01b408d805a0232135c30504d509a61828268839b0c1c0e641c7860e071a0e5c3070395042e184810a83170c0c18a414f8062053a0a8c03102a1052e018814a825704ac0c5431d85960c620b6c259003501a6034818700b105ae020816a81e303c402c404d808205b2000c001009a0c8418e432786e60c9a02dc20f0925007600e805b006916960c48058825304a40bf459984c20dc617d8599067d060e020818300b10c861b883208b330dd41b240d7807e035a1aec0410b310d561b98354863f0c7c1ae409b807a026a18bc30703fe0c5a2d1c30706311686022817e8b3f0c2c145831286670c24199459d861e051c0e7433381fe042a032c06501e906be1ba8332835306a402981ae82130c24084459b80aa015c00d418b8062062c0a54599831a05b201ac02b0069165e18183168b2b061c0d64593861209aa0c2c1850062049c0a640b5816a03522c8c36906830dcc1a041ed859e0c620dec1bb037a006a0f3c0eb05d506660f3819902b507a62c881e903da12f22c8c4b903ee138a0adc14702b5) (q (ReplayFast.packedGroup 6 0xdc61b38371097a039c18381ed043212d21b3c113068a0d9c1b8c34f0292039a119c34504650dbe25e820f09750d9e2e1845280c3033403080ca86af0334065802100c10d3e1a281e086930bf4204434580fe039a07ac11b08a903ce116805301ea03ca001c0030ad90c96001849283d7000c0f541838006060a079c00301e50c06001830080d3000c034432380060d1215ac003056901e60018078833f000c0cf43158006103a021c003008504fe001813e8253000c09442ff80060dca02cc00300b1006e001801a837b000c0de42a586aa0d32142c0030a5109a6001837484930914187851281e3047c1e34075800601d40d082c701e20bcc16c8315056908ce20984be816b094c05a40e781ce12dc08481130899039e08482110976044c22840df859e012406f40db850a02f407380db0691080600183b106de15720e3c30706ad05b6001816c826f04dc0e341f3882e046c1f840a18142150204ac24903e501be08d80228063156c12f402f8b220cd2016c2d304d100ae172831a801b02ac119400b80920f82001c37d0016000c22e83988007044c001400b80060df4016802f0316044407d83f90b2e09f4018825b04060dec15282a10016044c1c8400b82260e241c7838503660c3c122813306cd000e001818b0212002a001c1090006002e1c583a68007151c15283a302120dfc1ce802f005a0034005800305fe165c0188201040602141cf814500ee0254015806f0a590b9e048855885ab0b4c173427f848a09fc12f419785aa065c17340bb81760dc20c7c307031e14fa06dc32301b5050e0a2814305960e82190c217098d009e19280270ad205d42bf42d785ae131218cc11f02361122174c50b022612a216bc527022a116a13bc11b093505de141824504ed0536093817702990a3e16f834e851b046c21f4289823e044c21a42578226125a11fc28d051d08f611e83c5023e0ee211ec11b02260f4211dc23b081a045c224423b823a044c1fb422b823e13fa0fec11b088507262808113093905de1158176833306e40fe415387020e6a072c10104ad01be11d81cb040901b607282d705d1017e237819880b70b242d1402380b6008c1e185a9094e165c101844e804701b4244823d0b52129c181831902a6028c011823f00be090a036c4890b52129c037809b042201b40e4847282a7054c244423d847a08dc144423f8b5208fc25342898b52165c253423f8406084423941c9840607220a9c213042211942398089859e168a043c153064100060448087000108f611e8393072a16a4253820308e608fc10e819f08c908fe11e85a9094e080423e831b05a2080c2398459051208fc2174289847a16a4253820308e60e4c1ca84930b3508fe18183f5094a073c24f830f028e0a2418e8499048a04cc19085af04bd08f61ca8393047e08f42d2831a87eb105422382a7023a0fd2227c21f08e510be10e8464882b16a42534321848a0a0c1364315808e0132083c261064203f408341cf84520b8c18d4171861e06bc18a81ce8143158c0b88560804f0c942bc4009804e00240a240238146008c050438381a2171206ac38308f5006600c80d4881306e40dd84c887c704f40e543e1859e03821b5c2d305120b9a11ac2c1069d061e0c38234816f02dc06c40f380b20ad41b5818705e5018e07982f500c6033a1e7c3cf0236044c26743cf8872047c23343b184520daa1d7c3e307ba10221d6c3b1075e083c1d643b1842608641d843a582120e041d243cb862205921c0c11f02360e021d9c055040607fc11643a584fa062c084839a827f0b2c09f43978b620dda159c3cf04360854276427b84f604ac159438388fe066c227437187de123c05e841e81770f8421780bb08290d9e1b8825e868b0ad41a142ef84560daa166c0ed01c10a6e166826680d30b6c14d82c500d20bba0f9c28903e507f61b381fd004e071a13bc13104bd08fe11e8067047d05261018596806f018c01b40d785860d12054c0ab01520f2a05cc255029209da02bc2a50315014606b80d501720aca018c03100ae01441bd83a501660e2c1cc82a7072e06b41d98382874b0144059803100ae014408d8113074e0a9c1d281ad07660e72296c1330ae10ece0cd85748717046c22e430981fa0c22018c0310766046c084838a85470b141514333861a0cca295c09303a101a62b582db053601a417842dd804e050a15ac2dd00b100960128027013d02d615a80b504f5132e14583a9823616e21cdc3a902260e6a264c0c70295112e26484cb043a134a0ebc027010905960b281d70895036e06880da899308442644509842e100207ac05301e9112e08d812107c506460c8814c86030c04207c1010206006a03cc1bd003601e40e4435d88160a2c1fe418587e60a2c1f241658896075c08b840e80870dcc02c8043030901360bd804d02ca0d720abc57b0aa6055c2bb448d8a12129a17bc48d02260bda246c48d0426119a225c1d7089514a611e824304520dca147c28f0951148e108848a88bf169c22f41f385a607ca23bc11308ed144e1b8854c86eb0dd418d419f8346067c02c445d823e0dfa147c28f08b907ae180825503d50f7e2df848c82ff0b1c0bf40bf817e0f7a237c32d068d0d8e089846e824b04941b143298226122a092c32901d60492046c08d022113be08984ee8a1f085c107850e88db) (ReplayFast.packedGroup 6 0x7418c80ef001602c40548582803b09140cd825f0b1e0bac09680e3019e058c0e6401b82120f2c00d8043053e03bc164810900060c4412e83a9048a0c2c03a81a101e60b4402380e1001602bc00e81dd01920c4c06181e480eb042418882c9079e08742d180fe8087097418882a90036010c084815300b6011c073834280b7042418883cf021a016a00dc1090036012e03a808c803716f418383510212010c2de808d06220974154815300960c1c0dc80e5059e159405b801b051e05a418a404b843608f2021c31101ba081c084815301b2010c124804a81bb022402140d980860424046808900eb085c07f40438b7a042418883cf0086016e10e80fe8087016c188804b04ba0aa4084831102a6073c021406381de002a025c1090622054c03180150096040416781cf024e036407680dd00b1018e084831104ba0aa41648139020203cc16882c90622054c00183b100ea0504094806f01e2018c0b0812d0559040608480c5856604541e0408d823e052a00ac015020203140464025828a001c04d802480a30b040b3814d00a10556108847882a311b4137414d8582059c0c4817881e7068415580f2805f00bc2b3414b823611020a1c1fb03c1046608c831b04520162093c2df018e049a0a0c2d905f2050418d4137837604da0a0c2c9040104fe181818e8003051c2ce81d3036e000209dc1e9022a07ba09cc1090097046c025412b842e0fa200dc2c30035049e129827a82330b8402c40f1833e05ea01dc147007500ae116802a81bf04b419a40db823e03c2040c08109b502d616082df046a04ac05a40b98582168a057c0af048500ee122826d0b5e098200cc259003200ea020c0b901bd00ee0b482b8804f010401d802707550246093809080370d7c12981c101b6006a04cc0990ae205542b94097812e153a087c157021e04e2048c5490232024409cc5450aa902860d581890306015405041278126043c0ab411985ce055a087c15902aa15f2085c5b302a20c6a05ec05d054a0e0a03ac1a100ea0902025c0bd0442012a082c105077e08441de4105843e085423540df87920854269403984460cac01c40b7816e037a078c30b061a139205cc21f017102f61dd8213077d02e610883cc812b013c07c408b842e10ea043c3dd075e02f420c4081884a137426c8383095901ee0cd82d480e3046c20c406980e206c40e5406785a6021c1b54063834205fa014c06704710006014800080bb0c3c04a404b842a1182023c2cf008e0b32010c441043210e2001c1090006132c2a54003804203c413e80c70006012c0f1402182120082025c24b04e6049c0a5402182ea064c0784003800603c4010804b03720c141d2827d0101008600180210097012c08481bc800703c402e804b058a05bc001807b0b750086078805d04fa008202ec13f009603c41d2806902120a62025c0b90232012c078814302820e9409d8315070e099413e810b05de018c02c404b81e2042c0d280b9020a050c02e8343044e053404581d700060b940c4809b011609f409c810f03b60bf414d8241009605b2001c3a504fa0bbc1918003034e16b202ec0b900ba061209cc2cb02710176085816f00b9050e078810b01720a8c08cc105022a05cc14382950981042e05c8105021502e60788305074a09f405c81b9010303940f1813b010102e6078827d0232008606380b903c6050c01080cc82430c1418e411981e20e940348115023204820dec1bd050e115a0dec4a10516116a0d2c27d049906160c28287052a14441088518830b0614145850f0a410616190853a82e70c4416b828b02e505d608d82988243048414a840c82e71544250412187fa0a5c26240818496050404040ff823603fa085c1210236061207fc11f087501ee13e8251074a03fc2c982670216093c03d82dc821f043c1ab413f823e04841ae4139874a09f41358139027d03c60d280f102e60c44115828b02e90696148828101e2047c260417389fe0a2c25f416f84fa0b1c1d282ef000601640d282f480a3014415b40f181e204240b740bf817e0fb20b7c16f05220a4c08d83e482df0c4409081f281eb007c0e54081860e06f4180407b810201ea079c2c70add03c607880f501e6031c13e80ff05b615ac0ea827881eb03c4063827d05b615ac13a827904aa0d2a079c31103c20a440fe40f181e20c44084811b047d03c6078810904ed03c614a810901e901ee03d801a81cf0b8c02c40db837e07aa03fc16f01ce03c4119833b057605cc03f8285086e045c1fe407f8b2e01fc0c581ff053a03cc1b7834f057a0d1410d83b707b2036c1eb42bd8822086c1da40f385b20af417c80f306350d3e08e83fa868b10b428e80db0a3d0cee19d82bb81e20a9c0b74285822604741f2423381ce05240b7417381ce016c0784075845201d20b7c0e701e20c1c0b7851b04260d44286416f81ce03c4183811f0976084c1a884b481e303c4119816e81e303c42cb8233023e05cc1ed40f181ce03c41018233050a086c10a8516850b0f5410783d282eb047c29240f1846603c40b7811f02e7085428d40f1846603c41ed40ed81da01620b7c3c7042a12ea0b6c053015d02860b682ba804f009c04980a102e605bc0ba85428493067c1424233868a0d3c073823306ce12ac262843701fa0dc421180c1022e0c5c1fe84b9057e130412481b50975))) (q (ReplayFast.packedGroup 6 0x424000825d002e02ec08e801a800304240008153054e000402a804f0026003c002801102120974001825b0b2e0afc0ec80350b56080c0a2800705ca0c6c03f8237030e0242003c25d000a004c0a2800f010a013c02a825b0b5600d401f817d0142001c013808f021d000e15f8001001e0424002804f016600f40418009054e0154009825d05ca165c18d83b30b2a064401a800300fd0026181816b054e000404a8009018e0a840654009800217040848001001e001404182a700aa013c009801104ba076401a81ad00fe0024001c14500e6000a004c00101720eb2003c04f000a00d4007803f02fa028401380038132025a000c00300de000c000814904ba062c03f82a104fa165c0ee8007054e0c0c084800d00160064225800903da008c1a6805d003d008e1a0835506f2020200cc1130046117c0f6801900ba05542344019869a0cf41a0835b06f200b420d400d80ce018c026400b8212012c01d40018006062c2cb8205054e001c150810b04ba01fc13e81dd021200640158053031a002c043807d026201ec0248441090611ec0008089028e082c20f80f901d6161a000c1130046000406a847b001a02941b5400185a60c3c01c805d028e05c4219838d069a0d4c19f835906aa0cdc1bb836b00da065c2e28135033a034c0004019854e165c0ee818b04fa0a8412e807f040a042403a805b009a083c038812d00d2122a004c4db0a06139c2618023026601dc023400780060424003831704b600ba003c25d0006042401881190292001c089810501ae02b422f82c1033e006401285a0800f04640a4844b00820b040cf804501ae02b42d080190012051404f8007013500c6018800300f209140c58597040a097403f827d03ba042403e812d0262021c03d82c10092110423d848307820c3c0a381b50112107c028805906a60d8417d827103ce03ec0618195022216841b24059828e0c3c0c5827d0b2e0774196833703a2024c0af81950b420162024c2450226012419f80890a9a0304214408780fa04b4084819b041e01a42dd843f011202ac20e812503cd01a612281130b6a1384044830f095e109c07e80c10b3201a4083407d848a042419a833f068e06bc196807d009211ec241830f028e06d4295815c8093044c27184ed061e06d4024407d80e2083c23c811309c101ee266811308c501e6001818b0542042400540318006062c150827d0b2e07741538109009a091403c81490062019a03cc10900060a9c02d820f065213ca03ac47f022613a2038c147061e0cd419f8347035e0cb40ad815d0462024c0e9406f84b6042418b802e80cf13740898474808f06cc023827e80c70914018c523022601dc26284e9026606cc01881c480970844025405b892a044c27d404d8a0a044c250402f805e044c0a8400b8016083c025c4f10226121a01dc4d9022611c2005c4f902261242001c0030212002c00ec0750095002e02d810d00150056141803a8017000c084806f00b6005400e806700c601341d8805907be0854109823d079e002c134404d891a019c038830705d20f7c10983cf03da078405e804c80c704240018063038e0ba2031c11900a6042400183df042a084c0da823d079e018c160819f03ba168419281e1025a089413f82ed0b39007600181cf00b204241ef8215042608f41e782ff008a029c051801d013501d610883de80e30a24259405f8262017c0bb406f8902044c275406780ce141a035c20f07bd019e08984a280c704dc03c813d00fa0732030c25709f9016e00181090a2a000c08984fd041e13d2026c421022610aa025c47709bd0076081806b0039011e0238346807300e403d4049861212c2023c331038900e60fc805c8007000c0848380803b031c08840038212000a005c1a7058e01140264003823e0c44001823d042a0a32001c00301fe047c0054003808e043408f800301fe002e108828c80070c440a181c30016047c038809d008e08bc001831100b60f3c08d843d08620c34199836906820c9c1aa804900de007412380d10a9604bc15882af0302012c01c405b84260a32025c20d024501260058003016a0b0408c83a90346037c2d04047811a010e08f820f051900be0ef84d4803f134410884e0803b0c4c1b48341072e098c011401b841e02fa00bc25d010d002e084801b00060c440b2800b002e0074063854b0086066407f8357026614f40f6805a803b005c00580030752152c08680ff03ea04cc01740178622059400d808d002e031c02180cd003e085c07f834907c60072021c0c700c1007600b831102ca006c2a5808d0006031c00e831903360f3c0d4813106ae162200bc3110a960ea404681f70b3e0da41a08177079e0b3c1b6831f02ca000c0628049002e018c18c4017833607c4175400b8622059400d80030016031c2a581fb002e03fc103813306ae162a00bc01b0622059400580c706920d5c06680f500c1002e00580170622054c0b2801b059203bc17a82f1034e0ad200bc54b03f60ea406d800b0622054c18c855706d20db41a08339063e09fc0bb812d00ce0f3c03782cf0232067c00b400b8622059400d8003011a04ec00580c7003a0c64104854b027e066c2c781ed03510076188816501de032a005c01b0006012c188808d075204ec2b38369068209142a5832f079e08241b6831f02ca04dc0a7858d028e) (q (ReplayFast.packedGroup 4 0x5240028007043a0032003c121000d0036006811d001a045c21c400b800e015c00e8003000e052409082f6800f002c000800f0422001a007c36309ad002e000800302920722001c00b011a000a005c0430007002c00180608017000c0354009823e0a32003c4ef0909001600280088007000c003820f0015000e02b80010006083c27785b68007123c08984f68003042400081650212000400182110015000e0018597001e080c002400f8002000c2cb82030212002c1088008800b045c00240038212000c00080068017003c00540038432000c181800103da003408b811d0041003e08b811d087d00361ff811307cd002e005840480130fa40898400800b047421d40038212000c0008007000a0034004811d022e022a006c18b053a09f4000800706060c5c006811d04ba01fc08b843d088a017c1a88438801b0c5c0c5829d04fa0004003825d00fe042c006818b053a09f400080ab02260fac1f9830f00be00540a383e705a21604163831b00ca00a4179400d862e097403f83030806102c02f835107fd00260038509022604aa002c0030012047400480010476001c002819b047603dc08b8033083203a42c280370abd002600080070012083c005c11307d900261078404800f001c08e81170881001e1f78113080d001608b84368007) (ReplayFast.packedGroup 0 0x424001831100020f3c10980088003000c000812103f9000e001800b02ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10488 : (runProg 5 (evenMask 217) (s10488,get4 s10488 0) p10488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h109 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s10488 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2274,(R Z5117 u96 96),(R u1 Z18 1)⟩,⟨Z486,Z2668,Z5388,Z486⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5641 u96 96),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u7 Z1993 7),(R Z4264 u96 96),(R Z7404 u82 82),(R u7 Z1993 7)⟩⟩,⟨⟨(R u65 Z65 65),(R u62 (R u46 Z2368 46) 62),Z5206,(R u65 Z65 65)⟩,⟨(R (R Z701 u94 94) u110 110),Z2701,Z5409,(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z3384,(R Z5690 u100 100),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2070,(R Z4442 u96 96),Z2070,Z2070⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z2504 u110 110) u128 128),(R Z5345 u96 96),(R u71 (R u65 Z233 65) 71)⟩,⟨Z882,(R u126 Z2806 126),(R (R Z5593 u96 96) u100 100),Z882⟩,⟨Z1758,Z3776,Z6723,Z1758⟩,⟨(R u121 Z2125 121),Z4945,(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2582 u54 54) u58 58),(R Z5365 u109 109),(R u71 Z366 71)⟩,⟨(R (R Z1128 u82 82) u94 94),(R u127 Z2865 127),(R (R Z5617 u96 96) u109 109),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1871,Z3831,Z6857,Z1871⟩,⟨Z2244,Z5066,Z2244,Z2244⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2293 u76 76) u100 100),(R Z5121 u96 96),(R u65 Z23 65)⟩,⟨(R u12 Z500 12),Z2672,(R Z5393 u109 109),(R u12 Z500 12)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R u126 (R u121 Z2998 121) 126),(R Z5648 u96 96),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u71 Z2013 71),Z4278,Z7810,(R u71 Z2013 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z2435 127),(R Z5240 u96 96),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u12 Z771 12),(R Z2713 u100 100),Z5415,(R u12 Z771 12)⟩,⟨(R u65 Z1692 65),Z3619,(R Z5709 u109 109),(R u65 Z1692 65)⟩,⟨(R Z2077 u100 100),(R Z4464 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩⟩,⟨⟨Z293,(R u57 Z2518 57),(R Z5349 u96 96),Z293⟩,⟨(R (R Z1017 u82 82) u92 92),(R u126 Z2813 126),(R Z5598 u96 96),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1805,Z3783,Z6733,Z1805⟩,⟨(R Z2185 u110 110),(R Z4981 u96 96),(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2610 u82 82),Z5373,(R u71 Z370 71)⟩,⟨Z1195,(R (R Z2900 u54 54) u64 64),(R Z5622 u96 96),Z1195⟩,⟨Z1903,Z3859,Z6911,Z1903⟩,⟨Z2248,Z5078,Z2248,Z2248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 (R u46 Z2354 46) 62),(R Z5131 u100 100),(R u65 Z29 65)⟩,⟨(R u28 (R u12 Z552 12) 28),Z2680,Z5398,(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z3071,(R Z5667 u100 100),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u71 Z2021 71),Z4294,(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u46 Z2456 46),(R (R Z5327 u93 93) u96 96),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z2744 u54 54) u61 61),(R (R Z5514 u93 93) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1724,Z3713,Z5759,Z1724⟩,⟨Z2083,(R Z4624 u109 109),Z2083,Z2083⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z2542 121),(R (R Z5355 u100 100) u109 109),(R u71 Z319 71)⟩,⟨Z1032,Z2825,(R Z5608 u96 96),Z1032⟩,⟨(R Z1816 u100 100),Z3789,Z6749,(R Z1816 u100 100)⟩,⟨Z2213,(R Z4989 u96 96),Z2213,Z2213⟩⟩,⟨⟨Z440,Z2637,Z5377,Z440⟩,⟨Z1224,(R Z2926 u128 128),(R (R Z5627 u96 96) u109 109),Z1224⟩,⟨Z1928,Z3868,Z7147,Z1928⟩,⟨Z2253,Z5082,Z2253,Z2253⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 (R u46 Z2362 46) 62),(R Z5195 u96 96),(R u65 Z33 65)⟩,⟨(R u28 (R u12 Z563 12) 28),Z2686,Z5404,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1409 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5682 u100 100) u109 109),(R u28 Z1409 28)⟩,⟨Z2041,Z4306,Z2041,Z2041⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2489,(R Z5341 u96 96),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),(R Z2770 u125 125),(R (R Z5589 u96 96) u100 100),(R u65 Z856 65)⟩,⟨Z1744,Z3742,Z5800,Z1744⟩,⟨(R u121 Z2112 121),(R Z4939 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R u121 Z2550 121),(R Z5359 u100 100),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R (R Z1075 u87 87) u93 93),(R u127 Z2853 127),(R Z5612 u96 96),(R (R Z1075 u87 87) u93 93)⟩,⟨Z1831,Z3826,Z6785,Z1831⟩,⟨(R Z2238 u123 123),(R Z4998 u100 100),(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨Z473,(R Z2664 u123 123),(R Z5382 u109 109),Z473⟩,⟨(R (R Z1232 u87 87) u96 96),(R u57 Z2945 57),(R Z5633 u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z1971 u110 110),Z4084,Z7266,(R Z1971 u110 110)⟩,⟨(R u12 Z2261 12),Z5086,(R u12 Z2261 12),(R u12 Z2261 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2280,(R Z5118 u96 96),(R u65 Z19 65)⟩,⟨(R Z487 u76 76),Z2669,(R Z5390 u109 109),(R Z487 u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u126 (R u121 Z2992 121) 126),(R Z5643 u96 96),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u71 Z2007 71),(R Z4266 u100 100),Z7484,(R u71 Z2007 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u46 Z2370 46),(R (R Z5235 u96 96) u100 100),(R u65 Z66 65)⟩,⟨(R (R Z702 u94 94) u110 110),Z2705,Z5410,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3534,(R Z5691 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2071,(R Z4446 u96 96),Z2071,Z2071⟩⟩,⟨⟨Z287,(R (R Z2506 u110 110) u128 128),(R Z5346 u96 96),Z287⟩,⟨Z917,(R u126 Z2807 126),(R (R Z5594 u96 96) u100 100),Z917⟩,⟨(R Z1760 u100 100),Z3778,Z6725,(R Z1760 u100 100)⟩,⟨Z2136,Z4948,Z2136,Z2136⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2586 u54 54) u58 58),Z5366,(R u71 Z367 71)⟩,⟨Z1182,(R u127 Z2868 127),(R Z5618 u96 96),Z1182⟩,⟨Z1893,Z3832,Z6858,Z1893⟩,⟨Z2245,(R Z5075 u96 96),Z2245,Z2245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u46 Z2297 46),(R Z5122 u96 96),(R u65 Z25 65)⟩,⟨(R u91 Z535 91),Z2674,(R Z5394 u109 109),(R u91 Z535 91)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u57 Z3020 57),(R Z5650 u96 96),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u71 Z2016 71),Z4286,Z7813,(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 Z2444 127),(R Z5245 u96 96),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u12 Z777 12),(R Z2716 u100 100),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u12 Z777 12)⟩,⟨(R u65 Z1698 65),Z3620,Z5710,(R u65 Z1698 65)⟩,⟨(R Z2079 u100 100),(R Z4472 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩⟩,⟨⟨Z296,(R u121 Z2535 121),(R Z5350 u96 96),Z296⟩,⟨(R (R Z1018 u82 82) u92 92),(R u126 Z2815 126),(R (R Z5600 u96 96) u109 109),(R (R Z1018 u82 82) u92 92)⟩,⟨(R Z1813 u100 100),Z3784,Z6740,(R Z1813 u100 100)⟩,⟨(R Z2187 u110 110),(R Z4982 u96 96),(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2612 u82 82),(R Z5374 u109 109),(R u65 Z415 65)⟩,⟨Z1197,(R (R Z2904 u54 54) u64 64),(R Z5623 u96 96),Z1197⟩,⟨(R Z1921 u109 109),Z3861,Z6912,(R Z1921 u109 109)⟩,⟨(R u12 Z2249 12),Z5079,(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 (R u46 Z2356 46) 62),(R Z5132 u100 100),(R u65 Z30 65)⟩,⟨(R u28 (R u12 Z554 12) 28),Z2681,Z5399,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z3092 u58 58) u64 64),(R Z5673 u100 100),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u71 Z2022 71),Z4298,(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩,⟨⟨(R u12 Z161 12),(R Z2479 u64 64),(R Z5333 u93 93),(R u12 Z161 12)⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z2766 u125 125),(R (R Z5519 u93 93) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1726,Z3716,(R Z5761 u109 109),Z1726⟩,⟨(R u57 Z2086 57),Z4666,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2544 121),(R Z5356 u100 100),(R u71 Z322 71)⟩,⟨Z1041,Z2826,(R (R Z5609 u96 96) u109 109),Z1041⟩,⟨Z1819,Z3791,Z6756,Z1819⟩,⟨Z2214,(R (R Z4994 u100 100) u109 109),Z2214,Z2214⟩⟩,⟨⟨(R u12 Z452 12),Z2651,Z5378,(R u12 Z452 12)⟩,⟨Z1227,(R Z2928 u128 128),(R (R Z5629 u96 96) u109 109),Z1227⟩,⟨Z1931,Z3875,Z7153,Z1931⟩,⟨Z2254,Z5083,Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 (R u46 Z2364 46) 62),Z5198,(R u65 Z34 65)⟩,⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z2693,Z5405,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z5685 u100 100) u109 109),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2047,Z4308,Z2047,Z2047⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2498,(R Z5342 u96 96),(R u71 (R u65 Z221 65) 71)⟩,⟨Z875,(R Z2771 u125 125),(R (R (R Z5590 u96 96) u100 100) u109 109),Z875⟩,⟨Z1746,Z3762,Z5844,Z1746⟩,⟨(R u121 Z2117 121),Z4941,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z2551 121),(R Z5360 u100 100),(R u71 Z361 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u127 Z2856 127),(R Z5613 u96 96),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1839,Z3828,Z6786,Z1839⟩,⟨(R Z2241 u123 123),(R Z5000 u100 100),(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨Z476,(R Z2665 u123 123),Z5383,Z476⟩,⟨Z1235,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5635 u96 96),Z1235⟩,⟨(R Z1974 u110 110),Z4126,Z7267,(R Z1974 u110 110)⟩,⟨(R u12 Z2262 12),(R (R Z5103 u93 93) u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2290 u76 76) u100 100),(R (R Z5119 u96 96) u109 109),(R u65 Z20 65)⟩,⟨(R Z490 u76 76),Z2670,(R Z5391 u109 109),(R Z490 u76 76)⟩,⟨Z1288,(R u126 (R u121 Z2996 121) 126),(R Z5644 u96 96),Z1288⟩,⟨(R u71 Z2010 71),Z4274,(R Z7517 u82 82),(R u71 Z2010 71)⟩⟩,⟨⟨(R u65 Z68 65),Z2401,(R Z5237 u96 96),(R u65 Z68 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z2707,Z5412,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3568,(R Z5696 u100 100),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2072,(R Z4458 u96 96),Z2072,Z2072⟩⟩,⟨⟨Z288,(R u57 Z2509 57),(R Z5347 u96 96),Z288⟩,⟨(R u91 Z945 91),(R u126 Z2809 126),(R (R Z5595 u96 96) u100 100),(R u91 Z945 91)⟩,⟨(R Z1762 u100 100),Z3780,Z6726,(R Z1762 u100 100)⟩,⟨(R Z2160 u58 58),Z4950,(R Z2160 u58 58),(R Z2160 u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z2592,Z5369,(R u71 Z368 71)⟩,⟨Z1191,(R Z2874 u87 87),(R Z5620 u96 96),Z1191⟩,⟨Z1898,Z3833,Z6869,Z1898⟩,⟨(R u12 Z2246 12),(R Z5076 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u46 Z2304 46),(R Z5124 u96 96),(R u65 Z27 65)⟩,⟨(R (R Z541 u76 76) u79 79),Z2677,(R Z5395 u109 109),(R (R Z541 u76 76) u79 79)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R u57 Z3021 57),(R Z5661 u100 100),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u71 Z2018 71),Z4287,Z7828,(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2449 u79 79) u109 109),(R Z5251 u100 100),(R u71 (R u65 Z125 65) 71)⟩,⟨Z799,(R (R Z2740 u54 54) u61 61),(R (R Z5511 u93 93) u96 96),Z799⟩,⟨Z1712,Z3658,(R Z5725 u109 109),Z1712⟩,⟨(R Z2081 u100 100),(R Z4524 u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z2538 121),(R Z5353 u100 100),(R u7 Z317 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R u126 Z2816 126),(R Z5601 u96 96),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z1814 u100 100),Z3786,Z6741,(R Z1814 u100 100)⟩,⟨(R Z2188 u110 110),(R (R Z4983 u96 96) u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨(R u65 Z418 65),Z2634,Z5375,(R u65 Z418 65)⟩,⟨Z1220,Z2916,(R (R Z5625 u96 96) u109 109),Z1220⟩,⟨(R Z1923 u109 109),Z3862,Z7038,(R Z1923 u109 109)⟩,⟨Z2250,(R Z5080 u109 109),Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R u46 Z2358 46) 62),Z5172,(R u65 Z31 65)⟩,⟨(R u28 (R u12 Z558 12) 28),Z2683,Z5400,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1407 28),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z5678 u100 100),(R u28 Z1407 28)⟩,⟨Z2030,Z4300,Z2030,Z2030⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z2485,(R Z5338 u93 93),(R (R Z189 u76 76) u100 100)⟩,⟨(R u65 Z849 65),(R Z2767 u125 125),(R (R Z5587 u96 96) u100 100),(R u65 Z849 65)⟩,⟨Z1728,Z3718,(R Z5763 u109 109),Z1728⟩,⟨(R u57 Z2095 57),(R Z4909 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u71 Z326 71),(R u121 Z2547 121),(R Z5357 u100 100),(R u71 Z326 71)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2828,(R Z5610 u96 96),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1822,Z3803,Z6757,Z1822⟩,⟨Z2233,(R Z4995 u100 100),Z2233,Z2233⟩⟩,⟨⟨(R u12 Z453 12),(R Z2661 u123 123),Z5379,(R u12 Z453 12)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2930 u128 128),(R (R Z5630 u96 96) u109 109),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1937,Z3881,Z7197,Z1937⟩,⟨Z2256,Z5084,Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R u46 Z2365 46) 62),(R Z5200 u109 109),(R u65 Z62 65)⟩,⟨Z652,Z2697,Z5406,Z652⟩,⟨(R u28 (R u12 Z1411 12) 28),Z3319,(R Z5688 u100 100),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2049,(R (R Z4422 u96 96) u100 100),Z2049,Z2049⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z2501 u110 110) u128 128),(R Z5343 u96 96),(R u71 (R u65 Z231 65) 71)⟩,⟨Z877,(R u126 Z2800 126),(R (R Z5591 u96 96) u100 100),Z877⟩,⟨Z1756,Z3763,Z6622,Z1756⟩,⟨(R u121 Z2119 121),Z4942,(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R u71 Z362 71),Z2560,(R Z5361 u100 100),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R u127 Z2859 127),(R Z5614 u96 96),(R Z1126 u94 94)⟩,⟨Z1842,Z3829,Z6788,Z1842⟩,⟨Z2242,(R Z5060 u96 96),Z2242,Z2242⟩⟩,⟨⟨Z484,Z2666,Z5386,Z484⟩,⟨(R u57 Z1242 57),(R u121 Z2961 121),(R Z5636 u96 96),(R u57 Z1242 57)⟩,⟨(R Z1975 u110 110),(R Z4138 u96 96),Z7273,(R Z1975 u110 110)⟩,⟨Z2269,(R (R Z5115 u96 96) u100 100),Z2269,Z2269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2292 u76 76) u100 100),(R Z5120 u96 96),(R u65 Z21 65)⟩,⟨(R u12 Z497 12),Z2671,(R Z5392 u109 109),(R u12 Z497 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u126 (R u121 Z2997 121) 126),(R Z5645 u96 96),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2012 71),Z4276,Z7712,(R u71 Z2012 71)⟩⟩,⟨⟨(R u65 Z70 65),(R u127 Z2433 127),(R (R Z5239 u96 96) u109 109),(R u65 Z70 65)⟩,⟨(R (R Z704 u94 94) u110 110),Z2710,Z5413,(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z3591,(R Z5705 u100 100),(R u65 Z1689 65)⟩,⟨Z2076,(R Z4462 u96 96),Z2076,Z2076⟩⟩,⟨⟨Z289,(R u57 Z2512 57),(R Z5348 u96 96),Z289⟩,⟨(R u91 Z952 91),(R u126 Z2812 126),(R (R Z5596 u96 96) u100 100),(R u91 Z952 91)⟩,⟨Z1773,Z3782,Z6731,Z1773⟩,⟨(R Z2183 u110 110),(R (R Z4979 u96 96) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨(R u71 Z369 71),(R Z2608 u82 82),Z5371,(R u71 Z369 71)⟩,⟨Z1193,(R (R Z2899 u54 54) u64 64),(R Z5621 u96 96),Z1193⟩,⟨Z1900,Z3840,Z6909,Z1900⟩,⟨Z2247,Z5077,Z2247,Z2247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 (R u46 Z2351 46) 62),(R Z5125 u96 96),(R u65 Z28 65)⟩,⟨(R u28 (R u12 Z549 12) 28),Z2678,Z5397,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R u57 Z3032 57),(R (R Z5664 u100 100) u109 109),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u71 Z2019 71),Z4290,Z7844,(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2454,Z5292,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z2741 u54 54) u61 61),(R (R (R Z5513 u93 93) u96 96) u109 109),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1715,Z3661,Z5754,Z1715⟩,⟨(R Z2082 u100 100),Z4528,(R Z2082 u100 100),(R Z2082 u100 100)⟩⟩,⟨⟨(R u71 Z318 71),(R u121 Z2541 121),(R Z5354 u100 100),(R u71 Z318 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R u126 Z2818 126),(R Z5606 u96 96),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1815 u100 100),Z3787,Z6743,(R Z1815 u100 100)⟩,⟨Z2210,(R Z4984 u96 96),Z2210,Z2210⟩⟩,⟨⟨(R u65 Z431 65),Z2635,Z5376,(R u65 Z431 65)⟩,⟨Z1221,(R Z2925 u128 128),(R (R Z5626 u96 96) u109 109),Z1221⟩,⟨Z1925,Z3866,Z7145,Z1925⟩,⟨(R u12 Z2252 12),Z5081,(R u12 Z2252 12),(R u12 Z2252 12)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R u46 Z2360 46) 62),Z5181,(R u65 Z32 65)⟩,⟨(R u28 (R u12 Z560 12) 28),Z2684,Z5401,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z5680 u100 100) u109 109),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2036,Z4302,Z2036,Z2036⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z2487,(R (R Z5340 u96 96) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u65 Z854 65),(R Z2769 u125 125),(R (R Z5588 u96 96) u100 100),(R u65 Z854 65)⟩,⟨Z1743,Z3722,Z5772,Z1743⟩,⟨(R u57 Z2097 57),(R Z4925 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z2548 121),(R Z5358 u100 100),(R u71 Z329 71)⟩,⟨(R (R Z1073 u87 87) u93 93),Z2832,(R Z5611 u96 96),(R (R Z1073 u87 87) u93 93)⟩,⟨Z1825,Z3805,Z6759,Z1825⟩,⟨(R Z2236 u123 123),(R Z4997 u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u12 Z456 12),(R Z2663 u123 123),Z5380,(R u12 Z456 12)⟩,⟨(R (R Z1230 u87 87) u96 96),(R u57 Z2939 57),(R Z5632 u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1966,Z4060,Z7265,Z1966⟩,⟨Z2259,Z5085,Z2259,Z2259⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 (R u46 Z2367 46) 62),Z5201,(R u65 Z63 65)⟩,⟨(R Z699 u94 94),Z2699,Z5408,(R Z699 u94 94)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z3335,(R Z5689 u100 100),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2058,(R Z4430 u96 96),Z2058,Z2058⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z2503 u110 110) u128 128),(R (R Z5344 u96 96) u109 109),(R u71 (R u65 Z232 65) 71)⟩,⟨Z879,(R u126 Z2803 126),(R (R Z5592 u96 96) u100 100),Z879⟩,⟨Z1757,Z3775,Z6694,Z1757⟩,⟨(R u121 Z2123 121),(R Z4944 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2581 u54 54) u58 58),Z5363,(R u71 Z364 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u127 Z2862 127),(R Z5615 u96 96),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1843,Z3830,(R Z6795 u82 82),Z1843⟩,⟨Z2243,(R Z5065 u109 109),Z2243,Z2243⟩⟩,⟨⟨Z485,Z2667,Z5387,Z485⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 Z2963 121),(R Z5638 u96 96),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z1976 u110 110),(R Z4262 u96 96),Z7278,(R Z1976 u110 110)⟩,⟨Z2271,(R Z5116 u96 96),Z2271,Z2271⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10488 ok10488)
