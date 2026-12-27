import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733703893778460) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 128657491853515) (lf 8412697199984778100822) (lf 128657491853515) (lf 128657491853515)) (lf 7315742821)) (node (node (lf 253969) (lf 1053958868151468043) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 128654940913716) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 8191029983444245594120) (lf 5839167571) (lf 5839167571)) (lf 135255098540210)) (node (node (lf 117108525703317) (lf 8043735262827291246616) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 8265123229802647207990) (lf 1466419) (lf 1466419)) (node (lf 52233044189267) (lf 936830091722522644) (lf 52233044189267) (lf 52233044189267)) (lf 3522845)) (node (node (lf 14698373267) (lf 9150539909450900865052) (lf 14698373267) (lf 14698373267)) (node (lf 4094124061) (lf 131956428636256) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 7674737344151785357360) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 1089541) (lf 1080958477629521964) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 8412670155297269645356) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713566560397) (lf 8634085152666482901082) (lf 112713566560397) (lf 112713566560397)) (lf 7449960527)) (node (node (lf 1433759) (lf 1080989262411497483) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 9150539922645040398388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308434414017740820) (lf 7305703361494888349704) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577781975)) (node (node (lf 84022336846697872777953286) (lf 8855473066865280729112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187621) (lf 8265096210403906191418) (lf 3557187621) (lf 3557187621)) (node (lf 6510321693) (lf 747680004066017302) (lf 6510321693) (lf 6510321693)) (lf 3522861)) (node (node (lf 87971467526284) (lf 9150620974244193681436) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 972886384317087812) (lf 131407143526567) (lf 131407143526567)) (lf 3441003))) (node (node (node (lf 1237127) (lf 954863185621057590) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 8412724198492798189612) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 9150621011627589025888) (lf 7449731143) (lf 7449731143)) (lf 1080995317645164718)) (node (node (lf 14026940557) (lf 8633832914803465977880) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419007622332438) (lf 999917873659625480) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 210014640521278)) (node (node (lf 18143619768341) (lf 8486313007608072929308) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099679) (lf 972885282389524512) (lf 122610245099679) (lf 122610245099679)) (lf 3506491)) (node (node (lf 14966579351) (lf 119858042454056) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (lf 925799) (lf 3219847))) (node (node (node (lf 42333143932933) (lf 16107044871) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768366002312) (lf 8633895980591412068404) (lf 96768366002312) (lf 96768366002312)) (node (lf 7583965261) (lf 999887086058979360) (lf 7583965261) (lf 7583965261)) (lf 958563)) (node (node (lf 1466515) (lf 102264782405656) (lf 1466515) (lf 1466515)) (node (lf 11215841098488869093392) (lf 119858981978166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622509781) (lf 999876089398722572) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 119307817394313) (lf 125354795368476) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120623129) (lf 119861129461846) (lf 8120623129) (lf 8120623129)) (node (lf 123710025113761) (lf 972881984257245222) (lf 123710025113761) (lf 123710025113761)) (lf 3391821)) (node (node (lf 1008894837821505688) (lf 7527082324569524437036) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436383241) (lf 9150566961834990714964) (lf 5436383241) (lf 5436383241)) (lf 61030076801099) (lf 98965106622475)))) (node (node (node (node (lf 286731) (lf 1008892084880637959) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 128654404042796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140427) (lf 8412724221582542372950) (lf 51132727140427) (lf 51132727140427)) (lf 7584194637)) (node (node (lf 647179) (lf 1053959969609433174) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 8043699249423435006004) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 7674566185375712411656) (lf 14430150867) (lf 14430150867)) (lf 958517)) (node (node (lf 99516339626117) (lf 8855392002071987912728) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 8855491097756464660534) (lf 12282405043) (lf 12282405043)) (node (lf 1558296054712647754) (lf 8781541973183208931348) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3195173)) (node (node (lf 119859250954386) (lf 8265123215508996046876) (lf 119859250954386) (lf 119859250954386)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 1876194) (lf 7305793463174249873470) (lf 1876194) (lf 1876194)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 9150539918246993887276) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968260748) (lf 8855464095949909688410) (lf 114362968260748) (lf 114362968260748)) (lf 110620845065368920025317422)) (node (node (lf 1187857) (lf 6346382606463792283672) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 8634040095779488186420) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307530389) (lf 7305766411889671651336) (lf 119311307530389) (lf 119311307530389)) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 8412724206189379584058) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 8781505945485701529622) (lf 1826911) (lf 1826911)) (lf 3260721)) (node (node (lf 6375612447) (lf 94569274638376) (lf 6375612447) (lf 6375612447)) (node (lf 5704884293) (lf 8043744298613848326220) (lf 5704884293) (lf 5704884293)) (node (lf 131407143297191) (lf 972891882009526342) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 12482723851) (lf 92918464454789) (lf 92918464454789)) (node (lf 335911) (lf 8634103141776224976940) (lf 335911) (lf 335911)) (node (lf 14966989007) (lf 8634112179761805312100) (lf 14966989007) (lf 14966989007)) (lf 62129856946257)) (node (node (lf 11879587985) (lf 8412490000317058220056) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 9150611980239078457396) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 6124985642184786214924) (lf 122610110881943) (lf 122610110881943)) (lf 1974497)) (node (node (lf 1677910025) (lf 100066027552796) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 126457528238156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 855775192826560548) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 53328528777241) (lf 128654135607336) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023109831) (lf 9150621000632472748108) (lf 127008023109831) (lf 127008023109831)) (lf 8121098341) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 16644104312) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768366002312) (lf 8264979113515059462196) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709085573325) (lf 1071978764957499486) (lf 123709085573325) (lf 123709085573325)) (lf 974931)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 128655075131446) (lf 97318524526761) (lf 97318524526761)) (node (lf 136903762043033) (lf 8191291194421656813580) (lf 136903762043033) (lf 136903762043033)) (lf 3326223)) (node (node (lf 972861642219094152) (lf 136349911810076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120508441) (lf 128657222615126) (lf 8120508441) (lf 8120508441)) (node (lf 1013431976446263456) (lf 7674737338654227218470) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391829)) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8855446078252865290324) (lf 58829979623499) (lf 58829979623499)) (lf 13355938164705535279146) (lf 125353386082315)))) (node (node (node (node (lf 548899) (lf 11275395112) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 7896125292435443646508) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 8855464093750886432854) (lf 59928820162573) (lf 59928820162573)) (lf 7315497005)) (node (node (lf 81605370723245044590002182) (lf 1117012563415990362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944578930204834) (lf 8855355988668131672116) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134419) (lf 936823494652755976) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 6641530511650192507012) (lf 8265123213309972791320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (node (lf 14698569931) (lf 8781587009179482718228) (lf 14698569931) (lf 14698569931)) (lf 3227943)) (node (node (lf 33537319477269) (lf 8412724189696705167388) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911309471) (lf 136354877866086) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 972886383914434622) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1008905279020367883) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 8634040091381441675308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (lf 132507192058063)) (node (node (lf 3288473609) (lf 8486204919017992585240) (lf 3288473609) (lf 3288473609)) (node (lf 11812577420) (lf 8412697181293080428596) (lf 11812577420) (lf 11812577420)) (node (lf 118761551708308) (lf 7674728314962298044424) (lf 118761551708308) (lf 118761551708308)) (lf 958525)) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148162708) (lf 9150593969139103825978) (lf 12148162708) (lf 12148162708)) (node (lf 6510338135) (lf 8191246163922941165590) (lf 6510338135) (lf 6510338135)) (lf 3473717)) (node (node (lf 1319071) (lf 8043591156435308150824) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 8634058123372137234508) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 8781650087062056714310) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 14630838362) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670245) (lf 8855473077860397006892) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 9150639028225121796196) (lf 16040714443) (lf 16040714443)) (lf 7584194641)) (node (node (lf 1204243) (lf 8043591147639215128600) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8855491096656953032756) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 88520954929301) (lf 8264979100320919928860) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 117661971955796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690051153) (lf 936853181466918948) (lf 53332690051153) (lf 53332690051153)) (lf 3162439)) (node (node (lf 10625756950164884619280) (lf 9150503887250951602216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575865442438) (lf 8265105231896812109908) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8120999977) (lf 3359103))) (node (node (node (lf 112711552868493) (lf 1080976069815566412) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 9150422829054728552500) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 7010429355525432049672) (lf 132505178579089) (lf 132505178579089)) (lf 679987)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 8265060179407863906358) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930329) (lf 8781325800401094754324) (lf 136904298930329) (lf 136904298930329)) (lf 3227927)) (node (node (lf 12550660253) (lf 8855355975473992138780) (lf 12550660253) (lf 12550660253)) (node (lf 11584834534455804051498) (lf 125358956118106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7181492323) (lf 972874287944171562) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 11476983971) (lf 8264961094718503436332) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8855464092651374805076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407411962027) (lf 10201653272)))) (node (node (node (node (lf 1204359) (lf 1080956277062172683) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 8486421102795223040044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 8855491115348650704982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584211047)) (node (node (lf 1695889) (lf 1053967666190827620) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 8412670159695316156468) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 7305658325498614562824) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575)) (node (node (lf 7822230220957683957892) (lf 8486529178191163850776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 7231844335302459260950) (lf 6241869901) (lf 6241869901)) (lf 3162411)) (node (node (lf 10805813397) (lf 9150593952646429409308) (lf 10805813397) (lf 10805813397)) (node (lf 105015844126878) (lf 7896161338824648720460) (lf 105015844126878) (lf 105015844126878)) (node (lf 6912794663) (lf 999917877283504190) (lf 6912794663) (lf 6912794663)) (lf 3457383))) (node (node (node (lf 188423) (lf 1080962875676033076) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 8486484153190006341676) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (lf 1080995317913796814)) (node (node (lf 5436219409) (lf 6715371531134182948888) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 972886380290555912) (lf 1761367) (lf 1761367)) (lf 1711431637323710524)) (node (node (lf 7896026202252887867526) (lf 7822230220953321111580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309015) (lf 8855491099955487916090) (lf 4228309015) (lf 4228309015)) (node (lf 123710025195735) (lf 7674701306558673305632) (lf 123710025195735) (lf 123710025195735)) (lf 3309881)) (node (node (lf 1302679) (lf 102265856147496) (lf 1302679) (lf 1302679)) (node (lf 125358554316997) (lf 8486511192379956658252) (lf 125358554316997) (lf 125358554316997)) (node (lf 7584145509) (lf 8781650092559614853200) (lf 7584145509) (lf 7584145509)) (lf 3506547))) (node (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 401449) (lf 9150666019036560490540) (lf 401449) (lf 401449)) (node (lf 8781650092566125297862) (lf 9150666050922397696102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194289)) (node (node (lf 12013707411) (lf 9150395792063801491480) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 9150422830154240180278) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 972858892767887372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681)) (node (node (lf 119307817394327) (lf 116558702215196) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421721) (lf 126458065109076) (lf 3691421721) (lf 3691421721)) (node (lf 1585320401323032608) (lf 118760812396580) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3293511)) (node (node (lf 123705863938201) (lf 9150611973642008690728) (lf 123705863938201) (lf 123705863938201)) (node (lf 663623) (lf 8412697198885266473044) (lf 663623) (lf 663623)) (lf 991273) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 1008922871206674443) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 119858847760436) (lf 96218878664867) (lf 96218878664867)) (node (lf 1080978823360118928) (lf 7231799291609604079624) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023603)) (node (node (lf 117108525670547) (lf 7822338305145354944536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 8265096208204882935862) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117012018962530456) (lf 972865490374623252) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3375389)) (node (node (lf 14698373277) (lf 8412670146501176623132) (lf 14698373277) (lf 14698373277)) (node (lf 12550824107) (lf 136354072559706) (lf 12550824107) (lf 12550824107)) (node (lf 15772475619) (lf 972881984928333872) (lf 15772475619) (lf 15772475619)) (lf 3359067)) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 9150621005030519259220) (lf 129207314800843) (lf 129207314800843)) (lf 130857656139946) (lf 981868290710913048))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 128657491869899) (lf 8634058128869695373398) (lf 128657491869899) (lf 128657491869899)) (lf 7315742797)) (node (node (lf 385041) (lf 1080980466318344203) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 131953475846196) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107603027) (lf 7010483398720960593928) (lf 6107603027) (lf 6107603027)) (lf 991349)) (node (node (lf 99516071190661) (lf 8412670144302153367576) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 8855464076158700388406) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955625001034) (lf 999880487445233684) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785)) (node (node (lf 102265185861778) (lf 8634040082585348653084) (lf 102265185861778) (lf 102265185861778)) (node (lf 4094074925) (lf 136354475212896) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 972891880533131312) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 8486457131592242069548) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (lf 7449960495)) (node (node (lf 1695903) (lf 1080992562489983082) (lf 1695903) (lf 1695903)) (node (lf 90673421238057828838834188) (lf 8043744285419708792884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 7674638242969750470664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577781943)) (node (node (lf 84023517438318590189256710) (lf 8855491081263790243864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187605) (lf 8412670162993851039802) (lf 3557187605) (lf 3557187605)) (node (lf 6241820749) (lf 855766396733521942) (lf 6241820749) (lf 6241820749)) (lf 3178801)) (node (node (lf 1302559) (lf 8855491083462813499420) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 972891881875308612) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 8634085127377715462188) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 8855491120846208843872) (lf 7449862223) (lf 7449862223)) (lf 1076488969238724782)) (node (node (lf 10805715081) (lf 6641602569237720039448) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248573974) (lf 5534689831825006821388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 210014103650366)) (node (node (lf 1677910037) (lf 8633886960198017777692) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 119860458373196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 7674737335355692335136) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522875)) (node (node (lf 14966841503) (lf 123156577386536) (lf 14966841503) (lf 14966841503)) (node (lf 6912860231) (lf 9150611993433217990732) (lf 6912860231) (lf 6912860231)) (lf 991335) (lf 3375485))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812544678) (lf 9150404814656219037748) (lf 11812544678) (lf 11812544678)) (node (lf 62128917192781) (lf 1071944680097038368) (lf 62128917192781) (lf 62128917192781)) (lf 958547)) (node (node (lf 1728659) (lf 9150422813661565763608) (lf 1728659) (lf 1728659)) (node (lf 91882494582086001678942224) (lf 123157516910646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 972870987395973132) (lf 136903762043093) (lf 136903762043093)) (lf 3244303)) (node (node (lf 720660063086346376) (lf 126454307012636) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557105689) (lf 123159664394326) (lf 3557105689) (lf 3557105689)) (node (lf 15101272273) (lf 8781505954281794551846) (lf 15101272273) (lf 15101272273)) (lf 3457357)) (node (node (lf 1008894837821505680) (lf 7822230229749414133804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 565257) (lf 8412724220483030745172) (lf 565257) (lf 565257)) (lf 61030076604459) (lf 116557292929035)))) (node (node (node (node (lf 548875) (lf 1008892087498440732) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 8855446079352376918102) (lf 44535388921869) (lf 44535388921869)) (lf 7584194605)) (node (node (lf 385055) (lf 1053962168632688730) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 8265060178308352278580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698586323) (lf 972865489569316872) (lf 14698586323) (lf 14698586323)) (lf 2023543)) (node (node (lf 117108525670533) (lf 9150539907251877609496) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 9150639002936354357302) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 7674755343157132083220) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227941)) (node (node (lf 119859250970770) (lf 8412697168098940895260) (lf 119859250970770) (lf 119859250970770)) (node (lf 4228341815) (lf 136354743648356) (lf 4228341815) (lf 4228341815)) (node (lf 15369781444) (lf 7674728344649111994430) (lf 15369781444) (lf 15369781444)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 954862082686615563) (lf 10000343173) (lf 10000343173)) (node (lf 127005338427555) (lf 8043744281021662281772) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713499443340) (lf 9150612001129799385178) (lf 112713499443340) (lf 112713499443340)) (lf 132507192090855)) (node (node (lf 2214731789) (lf 85772107743256) (lf 2214731789) (lf 2214731789)) (node (lf 11812577450) (lf 8855401024664405458996) (lf 11812577450) (lf 11812577450)) (node (lf 117112149942421) (lf 7674701293364533772296) (lf 117112149942421) (lf 117112149942421)) (lf 16712130777)) (node (node (lf 100615582834835) (lf 7822176177757792567324) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025196665124454420) (lf 8486511182484352008250) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034775) (lf 7305793441184017317910) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 4228112407) (lf 9150359772062875484200) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 8855401037858544992332) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 8191291226307494019142) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 13690830855) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782921) (lf 8855464070661142249516) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 8855473108646722584676) (lf 16040730831) (lf 16040730831)) (lf 7584211025)) (node (node (lf 14027071633) (lf 9150359763266782461976) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 8634112153373526245428) (lf 11879702695) (lf 11879702695)) (node (lf 135804250415303) (lf 6272559594774731063308) (lf 135804250415303) (lf 135804250415303)) (lf 16644964576)) (node (node (lf 2214797333) (lf 8264961085922410414108) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 128656551526476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008928926440472734) (lf 118758396182564) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309887)) (node (node (lf 53328528777233) (lf 131952670539816) (lf 53328528777233) (lf 53328528777233)) (node (lf 117661570228358) (lf 8855491109851092566092) (lf 117661570228358) (lf 117661570228358)) (lf 925797) (lf 3473789))) (node (node (node (lf 112709673787525) (lf 16643981323) (lf 112709673787525) (lf 112709673787525)) (node (lf 11812544648) (lf 8412553066105004310580) (lf 11812544648) (lf 11812544648)) (node (lf 132505178595533) (lf 5460866824533992112136) (lf 132505178595533) (lf 132505178595533)) (lf 974899)) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 5903633724897170210836) (lf 136904298930389) (lf 136904298930389)) (lf 3227925)) (node (node (lf 972865490711134344) (lf 7822338307344378200092) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1405152774043533336) (lf 131955757547606) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1859683) (lf 8191246172719034187814) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 9150593983432754987092) (lf 58829979639883) (lf 58829979639883)) (lf 13355929156955920744490) (lf 128651921014795)))) (node (node (node (node (lf 1106053) (lf 11274616843) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 8043699245025388494892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 8634112172065223917654) (lf 51132458639373) (lf 51132458639373)) (lf 1957999)) (node (node (lf 1187975) (lf 1026943869403299936) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 9150503893848021368884) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 118756382900232) (lf 14698569875) (lf 14698569875)) (lf 974903)) (node (node (lf 7822122132367603810436) (lf 8855419023669752184856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 999917874464931860) (lf 122060489244874) (lf 122060489244874)) (lf 3260711)) (node (node (lf 33537050976269) (lf 8486511165991677591580) (lf 33537050976269) (lf 33537050976269)) (node (lf 860289795624386718) (lf 131957099724906) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913024071) (lf 8191246185913173721150) (lf 6913024071) (lf 6913024071)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 1026919680147488820) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 8855401020266358947884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465223) (lf 9150666044325327929434) (lf 5436465223) (lf 5436465223)) (lf 132507192058031)) (node (node (lf 5435957257) (lf 8633778871607937433624) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8486484157588052852788) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 972885280778911752) (lf 972894631594852500) (lf 972894631594852500)) (lf 893021)) (node (node (lf 118209782210711) (lf 7822194192156302082076) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482900) (lf 8634103149472806371386) (lf 1482900) (lf 1482900)) (node (lf 6510338127) (lf 972891878788300822) (lf 6510338127) (lf 6510338127)) (lf 3522869)) (node (node (lf 10805829783) (lf 9150395800859894513704) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 8855419052257054507084) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 8191291228506517274698) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091))) (node (node (node (lf 756683911430455428) (lf 15033491552) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 9150620983040286703660) (lf 2751766537) (lf 2751766537)) (node (lf 14966972615) (lf 9150666049822886068324) (lf 14966972615) (lf 14966972615)) (lf 7584194609)) (node (node (lf 1543675923) (lf 8412526029114077249560) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9150639001836842729524) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 7305577262904345001996) (lf 122609976533143) (lf 122609976533143)) (lf 3482023)) (node (node (lf 84122774184073) (lf 8412553052910864777244) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 119860995244116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332689952801) (lf 118760006991908) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 88521357631641) (lf 8265096200508301541416) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436399685) (lf 8486466160781729382484) (lf 5436399685) (lf 5436399685)) (lf 827433) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 963886877550231636) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 112162266251316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 972858892499451912) (lf 132506252353681) (lf 132506252353681)) (lf 13651122103079349665842)) (node (node (lf 99516071190675) (lf 128653061865496) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 8412634131997808754742) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454570708) (lf 6493974571253223391252) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277079)) (node (node (lf 14698143901) (lf 9150503880653881835548) (lf 14698143901) (lf 14698143901)) (node (lf 1414164371881812018) (lf 126458467762266) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 15504023779) (lf 7674701312056231444522) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 12013854883) (lf 8633895976193365557292) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 9150611997831264501844) (lf 120410416455883) (lf 120410416455883)) (lf 131407411765419) (lf 10200743947)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8633995055385167888428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 9150639020528540401750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584211023)) (node (node (lf 1302663) (lf 1053967664244621323) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8486457135990288580660) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 7674593206973476683784) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791)) (node (node (lf 7822230220957885309060) (lf 8634103130781108699160) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 7674566193072293806102) (lf 6241869853) (lf 6241869853)) (lf 3195179)) (node (node (lf 10805813389) (lf 8634103132980131954716) (lf 10805813389) (lf 10805813389)) (node (lf 105015575691422) (lf 8043735291414593568844) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 1071975471321563198) (lf 61029808136231) (lf 61029808136231)) (lf 3342697))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8634058105779951190060) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (lf 1080995317913796782)) (node (node (lf 9731940489) (lf 92369177608216) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8412724202890844700724) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8191246156226359771144) (lf 52232641372183) (lf 52232641372183)) (lf 7449862207)) (node (node (lf 7896026205551489900678) (lf 8043591149838238384156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691307031) (lf 9150639005135377612858) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162959) (lf 972881983854592032) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)) (node (node (lf 1564831) (lf 112161460944936) (lf 1564831) (lf 1564831)) (node (lf 116561924366468) (lf 8634085144969901506636) (lf 116561924366468) (lf 116561924366468)) (lf 8121016421) (lf 3252619))) (node (node (node (lf 352267) (lf 15436144742) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 100067638165556) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 9150666053121420951658) (lf 1712209) (lf 1712209)) (lf 132507191877809)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 112162400469046) (lf 16040583343) (lf 16040583343)) (node (lf 9076770979996205891734) (lf 8191020978444014092300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 119307280507017) (lf 117658213859356) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120623157) (lf 128657088397396) (lf 8120623157) (lf 8120623157)) (node (lf 123710025179345) (lf 122060286967844) (lf 123710025179345) (lf 123710025179345)) (lf 3342663)) (node (node (lf 123705863938193) (lf 9150620980841263448104) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 8486484175180238897236) (lf 5436399625) (lf 5436399625)) (lf 13282196226605658701864) (lf 3506559))) (node (node (node (lf 774704907479523460) (lf 1026937272333533268) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082665643) (lf 123157382692916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670224) (lf 7305586267904576503816) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1859795)) (node (node (lf 117110136283283) (lf 8265060162915189489688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 8634031089679745056822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1117015867454570648) (lf 8781370836397368541204) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3440925)) (node (node (lf 12550660243) (lf 8486457122796149047324) (lf 12550660243) (lf 12550660243)) (node (lf 104466155454634) (lf 125359358771296) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 8781505959779352690736) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 1017911383730471075) (lf 112161729380396) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 119860593524939) (lf 8855491114249139077204) (lf 119860593524939) (lf 119860593524939)) (lf 130857655943338) (lf 1008889888475185176))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8855419057754612645974) (lf 1679437) (lf 1679437)) (lf 7315742765)) (node (node (lf 647185) (lf 1008923973335646294) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107619411) (lf 7231844327605877866504) (lf 6107619411) (lf 6107619411)) (lf 958565)) (node (node (lf 117108257235077) (lf 8486457120597125791768) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154291458130) (lf 1071938082556903444) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3277089)) (node (node (lf 119857371906194) (lf 8855401011470265925660) (lf 119857371906194) (lf 119857371906194)) (node (lf 4094074909) (lf 126459138850916) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076771388835266596) (lf 8191291214212866113584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 8634031084182186917932) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362968260804) (lf 9150593986731289870426) (lf 114362968260804) (lf 114362968260804)) (lf 7449927759)) (node (node (lf 1695919) (lf 1080992560946429963) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307602444) (lf 8265105214304626065460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262509764628) (lf 972874285662470152) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577650871)) (node (node (lf 84023517546404981246148614) (lf 9150638986443679940632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074917) (lf 8634031091878768312378) (lf 4094074917) (lf 4094074917)) (node (lf 6241820701) (lf 972868789043773462) (lf 6241820701) (lf 6241820701)) (lf 3211569)) (node (node (lf 2214846487) (lf 9150638988642703196188) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 8191291225207982391364) (lf 135805726941383) (lf 135805726941383)) (lf 3506539))) (node (node (node (lf 1630343) (lf 1008906381149601846) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 9150593961442522431532) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 9150639026026098540640) (lf 14027448523) (lf 14027448523)) (lf 1974385)) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8634103146174271488052) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 5903624713299868942348) (lf 119311441748167) (lf 119311441748167)) (lf 2040049)) (node (node (lf 18143619768329) (lf 8855247889082935050268) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 123158993305676) (lf 135802505322663) (lf 135802505322663)) (node (lf 8265145767599913156766) (lf 972891879459389472) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162431)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 8634112166567665778764) (lf 6912925767) (lf 6912925767)) (lf 8121016361) (lf 3391869))) (node (node (node (lf 81000833945388945089052676) (lf 16107044875) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 102266661453876) (lf 96768366002312) (lf 96768366002312)) (node (lf 7584096337) (lf 118760007442494) (lf 7584096337) (lf 7584096337)) (lf 958515)) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795094032) (lf 125356540198966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441764505) (lf 972874285930905612) (lf 119311441764505) (lf 119311441764505)) (lf 3260687)) (node (node (lf 7969714099905612644488) (lf 128653330300956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120606761) (lf 125358687682646) (lf 8120606761) (lf 8120606761)) (node (lf 123709622460577) (lf 7305793449980110340134) (lf 123709622460577) (lf 123709622460577)) (lf 3490125)) (node (node (lf 1008894837821472912) (lf 8633886968994110799916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 663561) (lf 8486511196778003169364) (lf 663561) (lf 663561)) (lf 13355938164705535475786) (lf 117656804573195)))) (node (node (node (node (lf 286739) (lf 1053928081825431563) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 136350985551916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (lf 7315693645)) (node (node (lf 647199) (lf 1053962166686400523) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 8412634130898297126964) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916691) (lf 8191075019440519381000) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 117110136348821) (lf 8043744270026546003992) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 9150666024534118629430) (lf 12148170915) (lf 12148170915)) (node (lf 14967070931) (lf 972891878654083092) (lf 14967070931) (lf 14967070931)) (lf 3162407)) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 128658296356966) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369781444) (lf 972885284402790462) (lf 15369781444) (lf 15369781444)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 981883680853491723) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8265105209906579554348) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968211596) (lf 9150621008329054142554) (lf 114362968211596) (lf 114362968211596)) (lf 132507192090831)) (node (node (lf 5435957261) (lf 8043483061248158040088) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470540) (lf 9150548929844295155764) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307415701) (lf 972881982243979272) (lf 119311307415701) (lf 119311307415701)) (lf 16712122584)) (node (node (lf 100615985504407) (lf 8264898035527627112476) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482930) (lf 8634085135074296856634) (lf 1482930) (lf 1482930)) (node (lf 6510338139) (lf 7674728322658879438870) (lf 6510338139) (lf 6510338139)) (lf 3375413)) (node (node (lf 6375596055) (lf 98967321215016) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 9150548943038434689100) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720846534) (lf 8781587036667273412678) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 14228185172) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670245) (lf 9150611975841031946284) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (lf 7584210993)) (node (node (lf 14027202705) (lf 98966247473176) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 8855473082258443518004) (lf 12819243183) (lf 12819243183)) (node (lf 119311441649815) (lf 6493920523659648335884) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 1677893641) (lf 102265050841116) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 131955086458956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1004422578034032798) (lf 118758664650788) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 136350717116456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 126457663250566) (lf 9150639015030982262860) (lf 126457663250566) (lf 126457663250566)) (lf 7584129065) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 981896878013235276) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 8633913994989921583156) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 5534689829625983565832) (lf 132506252353741) (lf 132506252353741)) (lf 811091)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 136351656640566) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622493337) (lf 7010438369321756573716) (lf 123709622493337) (lf 123709622493337)) (lf 3162391)) (node (node (lf 972865490711117960) (lf 8265060165114212745244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1405189058061467672) (lf 136353804124246) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6913040483) (lf 972891879862042662) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 8486529211176512684116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355938164155175485482) (lf 702645113813434392)))) (node (node (node (node (lf 1204357) (lf 954855489039663144) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8265060173910305767468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 8855473100950141190230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856929895)) (node (node (lf 1302673) (lf 1053965467167572064) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 6494001586253917896712) (lf 981902380739747986) (lf 981902380739747986)) (lf 7986798679)) (node (node (lf 7822230220957885309074) (lf 8855446045267516456984) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 8781650059574266019860) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 10478164998020239958036) (lf 8634085118581622439964) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 105015844192430) (lf 136355146301546) (lf 105015844192430) (lf 105015844192430)) (node (lf 7449927751) (lf 972891881472655422) (lf 7449927751) (lf 7449927751)) (lf 3457381))) (node (node (node (lf 882786900221427845) (lf 1053941277911760948) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322024707362447494) (lf 9150548925446248644652) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6376005711) (lf 8486529217773582450784) (lf 6376005711) (lf 6376005711)) (lf 131407411994831)) (node (node (lf 3288604689) (lf 8855139800492854706200) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8634058110177997701172) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 8781532959386884407304) (lf 117112082825364) (lf 117112082825364)) (lf 892989)) (node (node (lf 6715326495144419672198) (lf 9150359765465805717532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8855464078357723643962) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 999887084515000352) (lf 6376087639) (lf 6376087639)) (lf 3227961)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 9150566957436944203852) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 999917878491463760) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859))) (node (node (node (lf 756688309476966532) (lf 15301640199) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 335909) (lf 8855491092258906521644) (lf 335909) (lf 335909)) (node (lf 16040714439) (lf 8855491124144743727206) (lf 16040714439) (lf 16040714439)) (lf 7583965233)) (node (node (lf 10134659219) (lf 8486313005409049673752) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 9150666023434607001652) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 7453151215494289850380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 119307280507029) (lf 8633913981795782049820) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 936856480001851428) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227975)) (node (node (lf 123705863954589) (lf 8486529186987256873000) (lf 123705863954589) (lf 123705863954589)) (node (lf 581701) (lf 8855401042256591503444) (lf 581701) (lf 581701)) (lf 991345) (lf 3408255))) (node (node (node (lf 112710479093893) (lf 981901273039798283) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 5903633718300100444168) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2023651)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 8633995060882726027318) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008925627905638552) (lf 7010483405318030360596) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293463)) (node (node (lf 12550643859) (lf 8043735265026314502172) (lf 12550643859) (lf 12550643859)) (node (lf 1414163272303001642) (lf 128657491050586) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15772459235) (lf 972881984525680682) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 15235080355) (lf 9150404810258172526636) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 8634112170965712289876) (lf 129206509478091) (lf 129206509478091)) (lf 129207851638955) (lf 954846692946640920)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 8855355984270085161004) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082885) (lf 9150666042126304673878) (lf 114912724082885) (lf 114912724082885)) (lf 7449960551)) (node (node (lf 1433735) (lf 1080989262411497479) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 8634031088580233429044) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879364) (lf 972868788104249352) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712130775)) (node (node (lf 1237015) (lf 8855464059666025971736) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 6510321749) (lf 972865490508840982) (lf 6510321749) (lf 6510321749)) (lf 3244331)) (node (node (lf 10537312397) (lf 8855464061865049227292) (lf 10537312397) (lf 10537312397)) (node (lf 860289795624386718) (lf 8265096220299510841420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563297027211302) (lf 8781650082664010203198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083))) (node (node (node (lf 581639) (lf 1116991672695062580) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 8855419034664868462636) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 8634112177562782056544) (lf 7449731147) (lf 7449731147)) (lf 8855513644349823500462)) (node (node (lf 10805715085) (lf 8412471985918548705304) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 972891877848776712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 210014640652382)) (node (node (lf 7896026205551422750854) (lf 8264952078723155656732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162911) (lf 7305793446681575456800) (lf 123710025162911) (lf 123710025162911)) (lf 3391803)) (node (node (lf 1826975) (lf 116559507521576) (lf 1826975) (lf 1826975)) (node (lf 125358017388676) (lf 8855446073854818779212) (lf 125358017388676) (lf 125358017388676)) (lf 843877) (lf 3449251))) (node (node (node (lf 614411) (lf 15435874315) (lf 614411) (lf 614411)) (node (lf 335881) (lf 8264961099116549947444) (lf 335881) (lf 335881)) (node (lf 6510223439) (lf 936836691275677728) (lf 6510223439) (lf 6510223439)) (lf 16174948529)) (node (node (lf 1237139) (lf 8412535036313332006936) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 8781316788803793485836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765)) (node (node (lf 88520954912905) (lf 119857237147676) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691323417) (lf 131955623329876) (lf 3691323417) (lf 3691323417)) (node (lf 123710025179297) (lf 130856380121124) (lf 123710025179297) (lf 123710025179297)) (lf 3195211)) (node (node (lf 725166411895472272) (lf 9150666016837537234984) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 581641) (lf 8634058127770183745620) (lf 581641) (lf 581641)) (lf 1925227) (lf 3539327))) (node (node (node (lf 918820095555379332) (lf 1026937269984591883) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129204361732267) (lf 125356405981236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898653840) (lf 7674521149379438624776) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859763)) (node (node (lf 86321931657349) (lf 8412634115505134338072) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080961229026295952) (lf 8412679167994082541622) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117015867454554264) (lf 882786895388770324) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3473693)) (node (node (lf 14698143891) (lf 8634031075386093895708) (lf 14698143891) (lf 14698143891)) (node (lf 4094124085) (lf 126458870415456) (lf 4094124085) (lf 4094124085)) (node (lf 15772442787) (lf 7305793455477668479024) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 55528894275619) (lf 116559775957036) (lf 55528894275619) (lf 55528894275619)) (node (lf 128656686547147) (lf 9150639019429028773972) (lf 128656686547147) (lf 128656686547147)) (lf 129207784521898) (lf 1035911486239457304))))) (node (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 9150566962934502342742) (lf 44535388921925) (lf 44535388921925)) (lf 7584194661)) (node (node (lf 253963) (lf 1035945571099918422) (lf 253963) (lf 253963)) (node (lf 129205167055019) (lf 7822338320538517733428) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839151123) (lf 7305631303900850290696) (lf 5839151123) (lf 5839151123)) (lf 958549)) (node (node (lf 117110136316053) (lf 8634031073187070640152) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 9150620988537844842550) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154291458122) (lf 7674728321559367811092) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3293473)) (node (node (lf 119859250970780) (lf 9150548916650155622428) (lf 119859250970780) (lf 119859250970780)) (node (lf 4094009373) (lf 128658162139236) (lf 4094009373) (lf 4094009373)) (node (lf 15369781444) (lf 1071975470382039088) (lf 15369781444) (lf 15369781444)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 12080021515) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 8855392013067104190508) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 8634103167064992415834) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449927727)) (node (node (lf 927837191354318982) (lf 1117021358502264843) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 8412679166894570913844) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 7231979435594699227144) (lf 119311307530437) (lf 119311307530437)) (lf 1117028512710705334)) (node (node (lf 84023517546408279848181766) (lf 9150666008041444212760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074901) (lf 9150548933142830039098) (lf 4094074901) (lf 4094074901)) (node (lf 6241755165) (lf 972881983183503382) (lf 6241755165) (lf 6241755165)) (lf 3244337)) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 5704818755) (lf 9150539935839179931724) (lf 5704818755) (lf 5704818755)) (node (lf 135805726941351) (lf 999917877686157380) (lf 135805726941351) (lf 135805726941351)) (lf 3539307))) (node (node (node (lf 79790579942186610048679940) (lf 1035927978913873974) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 8486529189186280128556) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 9150666047623862812768) (lf 14027448519) (lf 14027448519)) (lf 7584211053)) (node (node (lf 14026940553) (lf 7822194189957278826520) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8855464075059188760628) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 666609713080860684) (lf 122610110881991) (lf 122610110881991)) (lf 2040033)) (node (node (lf 2214797335) (lf 9150395794262824747036) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 125358016593996) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708973726) (lf 792724797103849508) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244351)) (node (node (lf 53328528793629) (lf 126455112319016) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 8855473095452583051340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 843817) (lf 3416479))) (node (node (node (lf 81000834017446539126980612) (lf 16643981319) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342758024) (lf 7822257255745224917044) (lf 11342758024) (lf 11342758024)) (node (lf 6510223377) (lf 999913474338046032) (lf 6510223377) (lf 6510223377)) (lf 974947)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914660876304) (lf 126456051843126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509721) (lf 7674701295563557027852) (lf 123709622509721) (lf 123709622509721)) (lf 3293455)) (node (node (lf 972865490711134356) (lf 131951865233436) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 126458199326806) (lf 8120606745) (lf 8120606745)) (node (lf 15101272225) (lf 7674728331454972461094) (lf 15101272225) (lf 15101272225)) (lf 3375445)) (node (node (lf 1008894837687255184) (lf 9150395803058917769260) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 8634085149367948017748) (lf 1663051) (lf 1663051)) (lf 13355938164705535475754) (lf 123154362793995)))) (node (node (node (node (lf 548883) (lf 11274616839) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8634103164865969160278) (lf 44535388872717) (lf 44535388872717)) (lf 7315693613)) (node (node (lf 647215) (lf 1080983766396960858) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 8633995059783214399540) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698602707) (lf 747672307484622856) (lf 14698602707) (lf 14698602707)) (lf 974951)) (node (node (lf 117110136283269) (lf 8265105198911463276568) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (node (lf 14967070923) (lf 8191291198819703324692) (lf 14967070923) (lf 14967070923)) (lf 3211559)) (node (node (lf 18143888187405) (lf 9150566931048665137180) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 131956831289446) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876164) (lf 7674737351848366751806) (lf 1876164) (lf 1876164)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 1008905281637974068) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 8412679162496524402732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 8855491117547673960538) (lf 1695823) (lf 1695823)) (lf 132507192090799)) (node (node (lf 2214731785) (lf 8412417942723020161048) (lf 2214731785) (lf 2214731785)) (node (lf 11611226252) (lf 8265123228703135580212) (lf 11611226252) (lf 11611226252)) (node (lf 118761551708356) (lf 7305793433487435923464) (lf 118761551708356) (lf 118761551708356)) (lf 958557)) (node (node (lf 118209782161559) (lf 6641602571436743295004) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148162708) (lf 8855446063959214129210) (lf 12148162708) (lf 12148162708)) (node (lf 53332690001999) (lf 7674737329858134196246) (lf 53332690001999) (lf 53332690001999)) (lf 3424565)) (node (node (lf 6375858207) (lf 7822230227550390878248) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8265123241897275113548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 999917877820375110) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457393))) (node (node (node (lf 6198790635083801870468) (lf 14227767307) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 8634112148975479734316) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 8855491123045232099428) (lf 14966972619) (lf 14966972619)) (lf 62129856716849)) (node (node (lf 7674638256168252833928) (lf 7822230218754297856024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 9150620987438333214772) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 7010429357724455305228) (lf 122609976631495) (lf 122609976631495)) (lf 3252619)) (node (node (lf 2214797321) (lf 7822257242551085383708) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974220161174) (lf 136353133035596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 118759067353124) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 10625756950164884652048) (lf 8265060171711282511912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200121478) (lf 9150666036628746534988) (lf 126458200121478) (lf 126458200121478)) (lf 991333) (lf 3539325))) (node (node (node (lf 112710479126669) (lf 1080976068271767559) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827026571307) (lf 8855274923874838855732) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 5903624711100845686792) (lf 123709085556881) (lf 123709085556881)) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 125354526933016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390276241) (lf 7822338321638029361206) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762026649) (lf 972859992816402452) (lf 136903762026649) (lf 136903762026649)) (lf 3211543)) (node (node (lf 10671595667) (lf 8633995046589074866204) (lf 10671595667) (lf 10671595667)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1071975469710950438) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 2886000675) (lf 8043600165833586163756) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8634103163766457532500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411962059) (lf 810731504870522904)))) (node (node (node (node (lf 1335429) (lf 1080956277062172679) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8412634126500250615852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 9150621006130030886998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211051)) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 7822230218758660702340) (lf 9150593950447406153752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 7010483406417541988374) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 10478164998020038557708) (lf 8855446047466539712540) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015844192414) (lf 136355548954736) (lf 105015844192414) (lf 105015844192414)) (node (lf 7449927719) (lf 8781587032269226901566) (lf 7449927719) (lf 7449927719)) (lf 3506533))) (node (node (node (lf 73735) (lf 1053941275965161483) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 8412697176895033917484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 8634103170363527299168) (lf 7449747535) (lf 7449747535)) (lf 131407411994799)) (node (node (lf 5436088337) (lf 9150287705672744402968) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 7674737322161552801800) (lf 118761551593620) (lf 118761551593620)) (lf 761917)) (node (node (lf 7895918115861830975622) (lf 98966515908636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309031) (lf 9150620990736868098106) (lf 4228309031) (lf 4228309031)) (node (lf 6376087631) (lf 972874287273082912) (lf 6376087631) (lf 6376087631)) (lf 3277113)) (node (node (lf 14966595743) (lf 9150404808059149271080) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 8412724216084984234060) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1071975472529522768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627))) (node (node (node (lf 756688309946753158) (lf 15301927012) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670217) (lf 9150638997438796218412) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 9150639029324633423974) (lf 16040845519) (lf 16040845519)) (lf 13577312605488510795824)) (node (node (lf 1220755) (lf 8855247886883911794712) (lf 1220755) (lf 1220755)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 8191327264458147414166) (lf 7674512144379207122956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 88520954929289) (lf 112160655638556) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421737) (lf 125358553464916) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401457348640) (lf 999907975236206628) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260743)) (node (node (lf 88521223381137) (lf 8855464068462118993960) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294601) (lf 8265123246295321624660) (lf 4765294601) (lf 4765294601)) (lf 925737) (lf 3441023))) (node (node (node (lf 112711552835717) (lf 1008922873824018516) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 7010438362724686807048) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023635)) (node (node (lf 99516339626131) (lf 136349643374616) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 8043735279319965663286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9150593986187843240088) (lf 7674566191972782178324) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3326231)) (node (node (lf 14698127507) (lf 8265096193911231774748) (lf 14698127507) (lf 14698127507)) (node (lf 12819325099) (lf 131956025983066) (lf 12819325099) (lf 12819325099)) (node (lf 15369789603) (lf 8781505956480817807402) (lf 15369789603) (lf 15369789603)) (lf 3490135)) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 8855473099850629562452) (lf 129207314784459) (lf 129207314784459)) (lf 130857656139978) (lf 963853892201398296)))) (node (node (node (node (lf 89070240841860) (lf 918828891043889196) (lf 89070240841860) (lf 89070240841860)) (node (lf 100616656707747) (lf 9150503889449974857772) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 8412724223781565628506) (lf 114912724082829) (lf 114912724082829)) (lf 61030076833871)) (node (node (lf 1695879) (lf 1080989263955099748) (lf 1695879) (lf 1695879)) (node (lf 33538393350157) (lf 8855392017465150701620) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879316) (lf 7231916385199915925512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712130743)) (node (node (lf 47832447000599) (lf 9150611964845915668504) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074931) (lf 9150503897146556252218) (lf 4094074931) (lf 4094074931)) (node (lf 6510321741) (lf 8191075027137100775446) (lf 6510321741) (lf 6510321741)) (lf 3457325)) (node (node (lf 88521223348365) (lf 8634112140179386712092) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 7674737355146901635140) (lf 131407143526599) (lf 131407143526599)) (lf 3391851))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 9150566939844758159404) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 8855473106447699329120) (lf 6375989319) (lf 6375989319)) (lf 1080995317913600174)) (node (node (lf 11879456909) (lf 8486258962213521129496) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8634085131775761973300) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 8191291192222633558024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 210014640652350)) (node (node (lf 1253401) (lf 8412526031313100505116) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 116561923440716) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099727) (lf 7674728328156437577760) (lf 122610245099727) (lf 122610245099727)) (lf 3473723)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (node (lf 125358554259588) (lf 9150593979034708475980) (lf 125358554259588) (lf 125358554259588)) (lf 6913040425) (lf 3187075))) (node (node (node (lf 1155085) (lf 15704580202) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 8412535051706494795828) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223437) (lf 118757994176544) (lf 6510223437) (lf 6510223437)) (lf 132507124760752)) (node (node (lf 14161207443) (lf 9150404799263056248856) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 118756651335692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 119307280490633) (lf 123155772080156) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120623145) (lf 136353669906516) (lf 8120623145) (lf 8120623145)) (node (lf 15101321425) (lf 972874287675736102) (lf 15101321425) (lf 15101321425)) (lf 3342667)) (node (node (lf 8264866511433774596240) (lf 98967589650476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 663621) (lf 8855419056655101018196) (lf 663621) (lf 663621)) (lf 61030211084387) (lf 85770966892555))) (node (node (node (lf 918828891648401540) (lf 1053958870097805396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102815948431523) (lf 126455917625396) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 972859992011096072) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 99516339658901) (lf 8855355973274968883224) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961228892078224) (lf 9150548930943806783542) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1794139) (lf 891794094777729044) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 14698373279) (lf 8855392004271011168284) (lf 14698373279) (lf 14698373279)) (node (lf 4094124077) (lf 128657893703776) (lf 4094124077) (lf 4094124077)) (node (lf 1053968771944571042) (lf 7674728336952530599984) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3473755)) (node (node (lf 29140078370853) (lf 117659287601196) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398221003) (lf 9150666041026793046100) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584194667) (lf 1080947482513244184))))))
set_option maxRecDepth 524288 in
private def p31787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e363e387c48ec31f1c3b047358f761cd2385c7bb0e151bae3dd86ea8e9f1efc75d47438e9e1d0a399c74f0e651c863a787208e031d3c380478b8f1a1e2a3c0c78d0f011dde3c687768edf1e343b747658f1a1d9237fc78d0dfd1e8e3d887a28f331ec43cc47638f621d8a3cac7b10f291e763e987b28f371f4c3ce474d8e9a1eaa3c1c74d0f351ce63c187388e6f1ea439b47058f521c12384c7c10e111ae63e786b88f971f3435c47c58f8a1ae23e1c7c30d711f263e586b88f731f2435c46738f7219ca3d9c7b30ce5397601d8e5c9d57010c7554dd5808a37526f1c0c71bc537ce0658df29b8f010c6e3422f808608ba11bc043046d08ce02182328463010c1184235808608d209ac041026904ee020813a827b010409e4057807e015a09cc041027104de0208136879f01141e743cb808a0f2a779c02d1bed36fe0218dbe9de300a405d80509ddf0b6c74f4e6f836601040a88e6e9ddb0764365471f8f621c7a775c5750bf93ba602081b302ae04d2773c2b91cff02d417047198e3209d238dce7f0e353b962b2847a83bf06dc2ae81de87a301141e84ee39cee1d1a3a5c7830e953b8619d8714945714c4515475f8e9a1d7a027c02b009d3b7e0de86e09dbb0314029c03f00a53b6e06b801e9db306cc0534dd9805a376276bc2d50c853b5622985b69da7030c02846f1819a1b8e22380a68dc3033436ec449014d019e36e8066809f054c0274091806e024401b86e10dc61efc3dd86d50de2011c0908239066a08ba768c05b1d353b3e1d18ebc8e571cac0484e5d857a3972766c0cd1d951d4e3a9875d8f821d72765c2c9014d3b2617980a69ceb024473a81229d8f010c16580a69d8b0cf438a4ec3867a3a6a2f0c5e11b9d3b0604c82fc8dd31ba40484ebf806e05140914ebd8bc60fc275dc6e101213a6604886e10f7e3a6275cce6104291ed63e387b50ce508fe01b823f0046011a75bc6d70e4d39b60a280af04860adc38ac0371d021e0c38a8213001a00147364e81806e1b6c37a8e808e571cac10c47498f521d2275ac0a508f51d6e3a6875a8dbb1b740484eb38a2a121429585049d630b341cc427380b609ca757c1bb06a93ab60d881a0920f1f5439ec7c70e7922ce45980e701d625f2459c90701da22ca755c2cb045d39f604a809b1cf93aa63ea877b8f8e1dea373c6e70121384e3bb878d0fb51da63e387688e331c6470982e09d4f06fc1a84ea58d2214c43604ea383760e72750c30707160dca74fc44b014d3a7601580549d1702ec74547118f761c4236bc7bb0dad3a6e01c80911cea04a274cc72305c91cee3e9873a9d2f1c6c73f82e29d2b39641714dcf8ce61ae46e787b29d271f443604e918d063a3e72687d18d72373c3e84e8d8f821c6a395c72b0e213a1601d8e848dbb1b843df86dc9d1700a403d4e898dc602423aac7bb0ea93a1e227854c9d0b07bc10a4e83874612ec1e346cf8292395a366c0390162095c0a480910dc21b8c36686cf0daa1bc4740c0470006048273fc7c10e4939f6015804e9cf711140534e799cea0242372c6e5012139de3dd86f09ceb1bc4395c7bb0dc51b963728e0f02411b46368872a8ddb1efc3764e57808e024472b86d480a300fc028470d8f7e1c32739c03f009d1d463df87509ce307340488e570e0539be06a81348de71bcc3d487129cdb04840238e6b8dda1efc36a4e69816a396a013c329004e0822733c6d10e29399616b83509cc71f543cfc7c70f3d398638a80910da21b9a72fc2d3051d39760f782129cb70b8472cc0910e46395e3df86e08f5f00bc03d4055807e0152369c6d30f5d37860168de09cab116c212439788a615321cac39701420e52729c1f303ea1a02728c12f06a1393e037842c9c9b1a343604e4b8d2a0f1425e4e4986120cba723c1c307323916052854a9c7f12242718e3e9c871a4c3604e4181fe38f271fc10d096138f6185832e9c7715543b487c70f0d38e624484e51c6f04042584e358616041c1974dad8c320f146d647b78f6e19ca37dc6fb0ed71ef43b547798ef21f4c37c4e338f021e343a04e318ece38be3e987789c5b12f43b387718fa61dc2397c7bd0e5d38ae34c811f097d38a6169828a9c4f0b441464e258762109223ec3f7084911d623a809908f9388e34384810939388600a83ba9c3f11342014e1d82a2386e06a81109c3332f41ec8cb89c2f0b8c70ac70d1c271efc39147458f7e1d121e6c045079a1a841e54e118eae383e3d486f29c1b0c2c1964e0b813e007a704c6b90f261ef43e444d78d42135c703c045089a0f32702c045089a0f2a701c44f0805380634e85429beb00fc0658df49bff115c0534dfd8cea19ec26c4dfb836e15126fcc69b0d5937de061803f1beb058402841e78126026c0f141e183ce02540f04df38ac237c6224847a9bdf02840f14ded81920bea6f5c2cf0c8137a622683fa89bb137433b84d69bcf136426b86a11bcb111c2a3c0450799150e2a380a30a85378e223847a9bc300fc06380529bbf06dc2b08ddd889215226edc03f088e0f326ecc03f018e01426ebc41d088a0fea6eac4470795374e2818dd18d721de46e7c7d30f8537360f8828a8f231f1c3c842a18542372e35c871f0f621f2a6e4c51907d214226e3c5a91b7d371628a85049b871f4c3e84dc1891a007a6dfc1f105a208da6dec4850a0536ee2308465177d) (ReplayFast.packedGroup 6 0x40be08f8d1f029e3202816cfd70aad40ae6e186bea05319cc3b7849ca04f0c1c1c5900ea04b19f419647318f2a1cc2811c4e11f09408635c8701032d407e1f48502a03b120c24f50198716406280dc3e90bd540662948e42a02f1e8c39f50158ae61a02809cf610bcd40463e886bea01f0dfc7fa500d8a42120c24f87671c5e402e2968504a013120c803cf690f7140167cf849ca0070b440f88230a00300c403f4fff8cce19b425e4ffd825e12247fdc4d909b63fe622985469fef181430e878d0faa3f9a7fac60504e21f0c39d83709fe707dc0fc86808ea71e1c2ab43f188720e8c1e3875307e13fc62ae854a9fdf10f41d1859b078d3fb602e843b0e9d3fae16181af1d11369e08183329a83369c2a98d409fd306ec1bb81829fcf1a3c35f4fe5819206dc0534fe388aa0f427eec0411fb93f862b785849fbf3aa42824fdd808a13727edc0cb017a335a7ecc5a9046d3f5e3c587ca9fab0b4c0534e75807239d2139c1ed053609ca7e9c6a30d013f4604c80970c7d1c6e15a82e10e3609ca7e7c0a5013208c47e4c01700a53f1e0dc80dd02793f162638fc388a60f4273cc1a51cf2049a7dac3771c5135de2f38b11871209b41bd42ff8f021f6c3bf87a30c2e179433386bc85f30bfc04b82f88faf09c430b8d768c430c441bd45378a6e188435e468b80f206822c9cfb51622164c1be8679065e3f1a2c9c69f1f6a19e41978b1106fa1a7453b8a5b0a620e2c1838ea50faa1f5c3ba869d14ee1a6c53f86b10d1619dc35584b114ea12043da859309792c4633c8fb5065e29947e1869d16221a6c58b868b0cee3f1435584b1161e0c9c7e74fc58c321b1458d4fb58d3a1a2c0728fb51f921b147e28385129a2c4458d81010c322c3c7e18fcf8d6e3f0429887671f9b370c35e4fc59f8a29947e4cfc51f913f2e01580529f930df41c080e50d3e1a7435b8a5b126e29dc1c5810114ea3edc7e3c6c714f53f1633c832c9f871b1c5894d25867234927e0c481093d3ede2408fb69f731adc7df4fb58d3619e47da83811f723ecc4b14fbf8a623a947dec5571f771e2c3ed4fb986fa29fa7dbcea5093e1dac3eb4fb58d362c5a7d9c0ff065d046e06b8182822b046c00a81149f63185c35f4faf8cf6161a7d6c7a31efd3eae24584ae9f5301e41584fa79f3e12927d2c0c100fd3e8e018842107753e8633e858c9f3f1dbc3e54f9d8a5a14542ab4f9b891612c27ccc3f71e513dfe2ff8f7e9f2f122c25a4f5b80f23d6a7cac7610f0d3e4e30285e98f861e6c2f44f91825e3e3e35284de9f1b1a941a744b3891212ca7c5c7c91f131e8c2f54f878cf616227c2c48909613e0e1d8858c9f031a94097834e9eff185c2f44f7d8aea17da7bdc3f70a253de600f8f778aee161a7bac7690a623dce3c385549ee30e942574f6f8a5a141a7b6cf3d1ed7120c3be8f698ed6127a7b3c2d307313d9608584b49ec715dc00f4f618f361f0a7afc45b0aa93d7624f849d01ca0e947adc1a1085a071422d85589eb3122c2894ec985d63b2279ec5171e793d5e08683309eab03b40cb4f5386ea3d4639d86f89e9f0a0c2fc4f4d8aea16227a5c7c3060a1cec1ba4f4985060dea7a3c7630efd3d16185837a9e870c141ba4f41821a0cca239c44908e6029a79fc56f0bd53cf624185089d470b4c1bb8ea28eb300ec3ac87551cce3a2400482149e7700c403e4f39836e032c36e4e11807212ec3d98e1102513cde15c838c9e6b15e42fb4f33805201f2774c0dd1dd114fe29f848f0a253cc60dc80dd03053cbe2bc863e9e5b0ce40904f2b81c20c2c0c14f29891e14e42894f27826a04f4264816c9e4b035c0d8819903053c8e0c1818701c6144a13ac29703da09d22d2c57d003d167e2cf85a50d013c8616682fa833f12242574151833e054278fc1b507313c7622a85469e370c241964f19808206fc0534f17838204d278ac5750b0d3c4e28a87b882a305440ee4ed980823b62788c0a508ed3c3e16681c30dc11bae0e186ea9e1b044c08d80d906593c2e06280509e1318b40534f0781aa04f2777c1bf00823bba782c5910a8d3c0e29186b89bff115c75f46eb85b637fa36fc6eb0dbd3c062bc85b29dff1bcc10c4efd8892152a77dc45307953be618283709def0cd41c94ef5898e0f2a70bc2b70b2e193470b82149d9f12ec0944ebf85b6190275ec6d105c93aee32782e49d73035409a4e9788aa029a13ac2b51d2e09d2741c2db0731382670485849cdb1ddc33947d38176014a3e7c0c1084601fa38cc05b052e1c623e6ce6b008d1c660f687188e3b0b6c1cd420984121c2c38e415d818605740158e728f8f1f2c3e2c78b0aa90d4e065847686970d2c33c83528123010c0484719856a1c62033c05900cd1f0601d8eb88e5700ec39547bf8056014226bc4d709b11ef615c82e48f77017475e47b780ba3b3a3d9c43b1d051bc602286f08f63069475f47ab834a39b2023c037008d16163428584842700ec109427580b609d21f6c05d07d90f1e01e83c6842f00ec10b421b8076086a10ac03b0429086601d8218825300e409441238072048a092c0390249049e01c8126824300e409043ef80ba0fba032c05900c90cae344832a89431a1c25044a58d0e1292251c6870945127e343849e84ef016c13b43f180ba0fc224ec6870939013e020804e8f531ef43db47758f7a1dd23c9c7bd0f25)) (q (ReplayFast.packedGroup 6 0x43c64a3838114e13d867b08f7e82831a1c540893714ca29dc53f8a5b07020c1c240903081a73fa469f8d951b6a007c0d781f104fe3cc46ca8d451b6a360c6868db71ada34cc05a82b9088600ec19e80d302821b926aacd55158a17fc5634d558c0e18045684aa7804e0b547f48a5f0c7e190c3628d3f003e3fcc35084f294bf0b5469f801f1fe609fc32186a10d460eb45358a5f154e0e2c2988d989a7f0eb44194027854e0a546aa8d7f004e341e0d881e2804f3fa46c581191a0e34fc0138d07007e01040b187ec804f02d415c801f03d2009a824c52720913c9e0e08f269dc3091c77050678572419a877c0b91d753fae01d8fea9ffb13947fe4e11835a384270bc2451c2d1efe06387bea18f1804863504b8c2e412a17fc5ff05fd3fc60db8ff09edf14547b747bd816a1ef23dbc4390f6d1ece01e87b2a1db05840a850a9837a42a2850c1bd21413f863008fe09fb30b647ec4fc18a3a3f02871c37d21c514360de850c9a63138c69847d380521f4a6e6c2d11b99438603e803121c143ae00b90e9851a439e05283fca1cb19b428450e380b63d0a870c02f1f2e100286fc45705aa029a86ec4531de9436e2318554a1b338bc28450d786220d3286ac0eb1f81434e81f8e6ea1a3035400a8f85077d433e33e85b28b6b05142da50cd8cfe0d4209dc13b1e0e05b2865c2971dcd432622b81c30a91418e0f79062a18f0ebc7f050c5944a182c5fd50c3870a0e1c4f34c7390e631fc0a18c72a18303340648568a17f172c26750bd8b9617042ea8c4ca17342e435286a31f8542e622986810796151c2d190b89c331a8c2b985ac8eaf38641ee8756a17703b47db50b98d4a134c1a844cf8bae17544ec4397899e0e5a286c0e30a1942de3798126a16b07ac16182129e6702ec79950b3837a046a858c681215f15ec00f4e2783e2389a856cff30d0217d414941518186015a05ec1b3017a0542855c14f015e011a854c44f0a1e152231dc1bf073518e631c80a50c75429e14182aa841b07ac109820d0e121c3a846c03100f533be639814919dd009e1268027211a0b82852c02d00a141ce2cd9072a147145c241849ca11707ac8454fd79fae1562850c50f0309427e0d280b51ce9048e0d684bb0245367e1f183e51b3d01963528354804b00940558064a13b161c84dc67b096932de27e84fb1913122425a4c87990a32241e98c869963011401f8caf996232bc1ef8cb6a1330f4c63e4cb187b232c284bc33d0f5542562b98586a127024c009819b084201f2848c045008219ec33a84dea11f07bc3e04e85857a3a127fec6a51ff942363848724a11708ec83d501d8a2e407269ecd3d07b634fa3abc3e51b511d563ab87551c1e3a24003812299630f5465850898ae61622843c67b0cea136a762c75d0e1d16d61618ec48b6316d433a85b080cb063c03250838ce219ac25e4f2f8dda048265dc6a1210931be34686bc910f0fdc2fb46df80f210b2077c09b012604fc0f2888680cb019436f80ee900315b473647fb90021fec04d8093027e07941f28c6f028e0114020803f07b231ea637c045007e0f6464347fb900232ec637809f01361b142a584e90ff5221e020803f110d35ae28a8e929983181c8164cbb808a00fc1ec83e519751ffe07584a48ff71fec23287fe98df2004022803f18de33041ed8dae9a631a7463a4ceb87120d5263ac0450082122426d4801900231bc362809f012611ec6da4c6f813e026c02280410a96152434e848f09b5221e4398887029631b60a38c6c910f0104439803f110b31d40a18c6e90e7053c0a6814919d5211610d86f302512006400813f013e026c04986c503ca11ec422480190021fc2423c6011b9d210e7e68784900313a42778801110a21cc421884690e7221404d809f09d2152c2778d3110b61a5c1e28872910b027c04e804500861a6c2d985b50d8a3cba439c885110e21cc28e85550f0a370c2ca86bc9a63011402180411a620cec6b54801813a026c021804106961a7c1a8831107311fb640087ec8ffb1ff41e287f69f433e841964d1b8fe220441b18824908b010401f884518fa051c6444845829e052468d4843908a210c8418840a10b011402185730b6539b634a8e6d1c95420e28e90818902392c2aa87710f0941fe00b822ea0fb17cc2fa85ac9e6f069c79b507b856e1f02770c1491dc141e633d867f03f541de266815b026d41d60f59073858a0852838ce0b0a8d41be31a85790b5941b604c80970c8541ae21083fa9ce3069c738450d8a1a062a834ce53045d419e12c82e4a0cb00e40d686e69e5b06ac06981431e59418e15e821aa0c300cc1de505f835604a282ec3f30a7d416e1db858ca0b31f243d185e491a71e8c3bf47f5826e0d523f7c7ef0fea22bc07589788feb039c07689028fdf234c49f80e915311fb63f687f501da1fba400d059100203ac403505981d2039c4145057891241563528680a0a704bc3529051891e144c70384dea09f06d47ea504b8bfe14b4825866d0cd21794826ce630d79412e29685ff05fe40ea24cc66d093216127dbc51d1f6d41261c39042a08f0fdc21550458aea09f42fc50438c22018c820c7c90ec6106a81fc6a509a940f618780fb066140ee28a852d0a0540e603c82aca06f13b47cd4d498672352281ac7670ee212fa819c52b205d40c634b85711b9d409e28e8687204d) (ReplayFast.packedGroup 6 0x1b24363826d07ce20d487e846f00e2365c21683a50562430417790f90d1220e441e876f10c622ce5f785c917f9218e252849d116603b424084e7130520f63e58607099d20e662785cf18b520d6344826d10be3d8443148298d8e1b241f98829165a43f40388d97154d20a61f9826d07ce20d487e846f00e210b46cb83a51aaa21fc34388291a5120d641a883d10721a0c7b051138d1243e237ec68917de1bf45924fad8d061a1c5504a6f94ea1a1c0a049518c323f9a40ac1b1014d009e1f983e7004e20545978f3110ee29748828a7b12a22e0c1ad834b15c525464a886c514dd3d2e3448f60965f0fcc59788531b2f09fc0c08d97003e0ed42164b2f87e609b41f38a7b0d1220bc87e8b2f16fe39e64498b20965f0bcc1584b21964234343e48fad187122567a58893870a257a417c895105e224c5968e7894df1a241368b7f165e29bc5c04b2f9ec22cba7a5cb7b1cf31a24686495186fa0e144a84ad7807239e240ac02710290dd63a1837494df17fc7a54141950617fc0a0481582ca0fcc43b881508f6255632e82b0900f0df41c289548fe325141c08a6e82cb205420e83f3100e365c009880b0126010401f847b0d8a341c2c3909109e6059407787f0900f20541f9826d07ce2b5c4038d96a223440c7a98d0d0f923eb45f84ad7902a0fcc56b8a6d08f5443e2ff8c52a21b0e14885c96922130d944945101972a0d944e450f99a1a3d845c450f7870a259244fcd0d0f923eb444f4ad78d0e0fcc13683e708e243f45968ad69b2f43f4536c0cd0561205640a842d0a2229b46cb90ad8cea16227b0c5ff1ec136b656885d515a5365e7f98d6385260b241584a6d92960efa4a9c1c911dd240e5328381126d210659d88a31e95034e35c87c90e861e8c1a580d312a5205621683f3030209fc40a884112060ed487c490382fe09b41f38dad077e19840098033005a43f415880c905e63d4c36586ab0d3a1a7c6b1816d0276343463989029083205413f8181085a21041da880b003e024c6838041007e1fb40b186ab09f9210640a842d07e60f9c1df8013006643f415880c905e60bbc6ce8841070a24a42e9896090831b2c13686ab1b2d20a63369004902b09fc1bb8379030210b428883f30d0215ac5368dad076a007c01f8041008620a41aa884106ae099c40a4dad84da0f9c1df801321fa0ac41798dad1ea729d41c289589b5b21fc3448d6322063e2a6b1cbef0b962fea43fca99153a21ee3428d0c900f20a443f880710f61a241c28d0c94db0de4288868104fe060421683f31ac60ed4405801f007e010404990911a0e1fb40b184f48fdb010401f81650fda29b26b1c3790a221a041f383bf002600cc87e82b105e6358c6ce838512ce172c4b04d9d9506172c53e4d638ad61a1c13690f31a52358c6868b8912c2119430b80ed1a21365e3438d631a1a25846bdc0ed14d9358e5c985cb170d34a66aa87c90f4617ac56285cb15a12cb6412838510052b5e42b8d0d10bd29a65958ad714d12cae5c58b2986b62b9256bc60121ed2aa653e85cf150929a67a58b1d06b62b5a52ec1f105a20a4a4a7cb870dfa2c62108c2110c0e266a4a5c017002a0a4c050818290ef025c04a8293003a060a405c0d7023120265688acb155211946d644f782c613da37ec6071e9508462ff86011339009e28883f304da0f9c14a805f054e108420f807700e24414013880b21fa3cc443b858d0ad619f433a8573215a0acc16a82d106aa253c52e82110dfa2d52108c68912a220244c9894b06fa3d2c30e838b0bfe365c6b18d291af6367421a8211035a02e474a46fd870a3d5437e86f90f461cec2f68f430c3a2caa52ecb2d17cd253e534893d157e2af452e83810c3a3a8480b85ec90ef21dc344894f0d122cb4594899112a2180487d4b29870a3d5481086f90c021cec7a18b28964317fc3008c3890ef29a455d893d22022afa405c895105e202c43b90210c02163c449494f929e2c845f18be70c023d2a596c995165a0e147a950fd84f605fc0534a6791262254417880b10ee18048104027804e43f42c7826d07ce299c344894f220f2d6c6868b56929f0df41c2894ea20b0b4c7f481bb0032029a881c5ff0c022fc2533ca991272299c54e91018d0a18042b783811f1543f60c0827f21f3213400f4d0d8c0243e2013c58f004d29b667c8d0d0aa6344a530c61d1599254e5368ea114c1009e02f8953004d43ee1be8f4aa1f315bc7c549538d0e09b41f390f921fa43fc4a990faa1ff0df41c2894ca1fb1ad487d8601162a3d4c4b04f519ea2065a87dc96516323d4e07683051ea6065a87cc27b02fe029c42b90f92042200a87cc60110bd254e3e190210e761e6c2f5866f0ade0dd44a950218d0e0e140769020a1ef2e5487ac35b15d1228e62d860718a1226644c85ff0c02227a44cc8990c0e228a879c2d50c7d009e34382a70a2209b41f38027003a060414982d50cbe35546a0ca81028324dc5328a8307023d82069c5eb0cde15bc1ba8a6a804f0a9c01380d30cbe3554412801f1fe609fc365869d0d3e1a6c0a0493f94d60e0449f4d3f9502180453e4aa7950a29f452fc5c91505034e68382d51fd218fc32186c5104a007c7f986a101a613cc52f40d389e63502013c119054e009c55380d30362060c13d8d3f014d034e0698d3f003e3fcc355865f0d95250e53683811285))) (q (q (ReplayFast.packedGroup 6 0x4586241914322161df27c4ca811efe1e843b58a790906458453f85731f1145668928a84a23b4564541499fa28e09b41f391550d12267c88e8f6116b54476344826d07ce44745fd499fa2aa09ec8a38027133e2694136916b0baa45e28bdc0ed12c945e64c68e1f07ce2e4c8bc835b1c322baa8bccb7722c22e3a8bbc4830efa1dec3b58787093a45d61ef8554a2e712948b8c3a50b1d45ae344826d07ce2e5c7b08b94a2c317b48adc7a50f023cf28aac3e704da451c4cf8fad15023d845414f899f1212728a7c1b901ba06128a4c671093d44461ad8aeaa013128c7c4c3a50b193da6065847a934b267c8a3802704da0f9c4d28d419f1240243448fb922221a246a08f6112ba3da44b04fb98d123ee4892c38512d140262ff912522513e2654189671a830e1488949a597262a045ad90f7134a17245c349a58d12228c6288c31134a120c0768b218f721dac562c3ad09452636228863e91672b1434488b3131a35041c2914f12ed2636344898d16420e144cc8991132e26247b4cf7f0d1a15bc24187a1063e1ea24c6c98d0bfe3da47c4904b2011442e3b58327093d40262e4898a9f13412c4c74f698d120e140768c279f161ee43368f689167309c4598bfa984f309c6228c370b92310a613cf89184e26942e4899a984f1a241c280ed2216452480485c9184d452661f8c30a217181c7b58c269f1330bc8aa8f6a958b3554562916b1f122aec56185c915813e267c4910b0b9245168258ab0a217412c55c4f89956e2b1c7c49142958b2b145694ea98d1234344b0499fa28e009c70f826d07ce442c22284510d8e08444ce8995133e1a246118f5322e5308e344899d1d52224c7b08c229d531a248ad8b7722861dfc3d185ed171d267e8b5917122c245124cace1f133a1b1c1f38ea92292387c4ce86c707ce3e7c21683a5133e265461080ed0906128c3b38e2f1e79267e8bb8b750a5a450c241877d0f021dac3ed84a322da03b44cf4f9f8842163a4cec57322bd0846363826d07ce0844216805f133a458c3448e792222456c4c6c98d171126765408b5b1726267461b89950c0e40824ced0f70d122dd48a187810f96181c5c342118d8e0f9c1d2821122c61a2473c911122b626344ce8c2901da45d2108ca8116b643dc34483a5042230dc4ca8c211f3e310a108c3a521ee45dc5ba86892286120c3be87810ed61f2c25180ed042145de617915522eb450c2418e31094545ce7b08bdf17d145c655e85c115813dae7b591429cf31a2473c4f9f8c0e03b42418f9f094541362328fd6987f37448a14bdf8d122f7c8258f61070a25d25efd14b17ee2f7c34785ed0a5a4132611cc23187e265c24185ed01da3da43d0516f8ae23e2a8a2cab7228a2b328a4cbfb17ce2f748a48bf49b6314d46d84ea9957e2b4454e8ab5159614b48a18ea922db1a3c30c86bca2d72a548b4ca9f20962a5a8a2d14311a617b24c6c6890c0215bc68685eb070a1e948a2898c9a1f309c232852d1a1d455e8ab8bfaa2cf033417e516587220d3a8b1ca7b150645868258a78a2bf1a6c2d6515d972618645c6515ba0963d841c2895ca2b30e144b34db1878a36c28abc61917e945564d180ed17f5454e4e5835715d5454667d8d150aa634428a7c975209625fa8a6c6170c3a30fa8a5c6170c3a2fda530c61714c1452630c852d08ca36e28a3c0271af6442a886c689221a34328a2c7812287120c81d5141893a12f41e98554a27f007c18c8f6d89221a026bdc45108d6028c04c86c90cbe0bc43628e1f04da0f9c0f18185002a44fc8a08f6d00a6162433d8675002a35ea89bc483226e3cf27b6c6891eda441a8a0c2f10d8a440289fc2f10d8a2a1489ec5d9135944ee55a8abf090644e681d91379c62127289ac6c5155135ee40580dd09be35ea899c49102623e3a885c0270805441e7a991069edb3db48855131972a2ba41af89c89af7058c6bd512f92d244b62e789609edb1a241c280ed1a1a3db45b84d7b89f631cc47388ab1af623b2895ce2f0f0944a67a9887e912b44a435a8385112a25744b08f891edd44a63448d0d224f2dec4b08b5716e23dbc3bcc7791ea9446613686c51f5a2a0488c86b51ea6449653c8a7d1e7a3e262b78f890efd446688c8a80804f009c88fc3f302f205cc88f801b00f20ac41648ecb052611bc00b81f9085a16241df511fa23e05e41f981770a2205cc03c82b10d96006c1648ecb0526032406280171fe61a2c08b86ab0d3e1a7409dc13b02d5448e1be8f4291830d9c1b288c0a2431a2459d837d1081006e00d809d0525447e03c83f302f205cc6b1801b1d920ac288ecf6116b9446e3648be68bdb15c430e85ec930743fc88945df8bbe1af22f4cd551a1a260c2f451199a1a29f288bc293013a007a88ac11d097d43063b38dc312a12b1656885c915893ee66868f6118a5365e5c98b870b922e526a0cd0d1ec22fc25f7cd0d1ec23042553c35b129129be5ad8b7f12ca03b47db8b689307185c563419194f624dc53b8fb703223ee241ac3b50b19009e1f9826d07ce009c36486c710523cc443b9105106a1a2487f89831ec20fcc7988877220a29745cb835b06962baa4c1ca5d129f2e54431c35b06962ba241ec689129e2e4a41cc6b51a8120d61f3826d14de2a02414c6c70d920fcc4148835070a2cb44b3896921fa01c46cb85c912c120d6414868907e6) (ReplayFast.packedGroup 6 0x1114216483992a6258239fc3b300ee100c235842c8d63028c1cd46ab8b9e2e1a2f5c8c1172917a613f80d316661cfc6e080d30e7e09fc599883901a62ccc13f873f0d5620f413683e7124617ac27585e90d623ee41c285d512cd1ac654185d5150917a688985e88bd720f42f586ca8d573b6c25845eb81a6248c41e873f06f209fc599826d07ce1ac400f86b501ae12c435586810ad617ac3d2878122c6224c1c28f6f12b9248e48d86b1107a365a43bc4af083a15a241ec0d30e7e09fc599826d0d8a20f443b8aa9070a44ba48dd0f7150121de36486c5105e0f9c43d873f1666387c00f80dd155221dc5bd889991322e2a44fc531180122665b28b710d1a3dbc29684850efa1dec3ba8787097a0f642aa48779f1e2caa41ec27f10730ec476d84b4905f1b143f8cb870b9e2e5239fc015232a0612358c37706f2034c13683e70d8a1b1c2018099014611146838185002a035c06e889f096213bc27186ab00a20d3c340856b07621ac434487f11a1a39e45f7873f1f1614ac2ff891d205e2c0a3f8c82f16fe172c3f8482f9336313c61b891b01ce343a3f8cc2f124630648198b088d6329ec6948a810d0a3d0a069c48b07e620bc00d80d300f205dc0b98375222e09e47f982b1014e0f3406480c5019a1a2c36f84ad0ead0dd61d98f6481a7122c417894b01a60ec425a80d7222e07e42c640d381a620bc87f83750d120fcc44c8f3110ee441452e826d07ce43e4431912086eb034c245882f1296226444f83b121fe09b41f3868921f220f2069c89907e6122c4178877220a0dd4069894b21e21fc441c911701ae12d41d886b090731fc40fc8f830d63172449f40d392963cc452e826d07ce1ac488b80d7096a0ec46aa866501a51ac613681f91f0636b42f4c5e910f61a0c56443758916252c13683e70d8e227c21083750d6220e244fc4af096a13bc06b81108ccb1a0c3428ac886eb252c1f990f310ee09b41f3847b085a0ec453d889f079a1a6c34e88090bd23d6c43d86650f4e0dd4535489f891609b41f38ff3222e0384340856b1a521a1453e4899891620bc79883f310ee441452e826d1132035c25a83b10d8a2aa487f8689069629a244cc82f1e620fcc43b91051296297413683e7222e07e47c186c51552253c87f86891a1a226487f86891a1a2e2a44cc34b165120be1f9826d07ce05e40c083770bda122c417804300820d2c444c825106721a41ad883e905f004c69886c50d8e1fec41783b1095e12d42778110905f2cb441788991112227c34286891065222629888888bdb060413f90fd003e01c41d98a6d0859009e01385ed233346548b5818aa0131a1c3dc8f8b0ed615ac804519786fa2c6a8b5c01d22d546560518402a32706ec1cc51918ef63dca8c7c37d16393d6e6aa8f5aa31b18646d8518b8d521b2a8c4c365138143963628a849e973d2c5ba45ed8bda009c8728abb1c66250c8c3cb5d0b922d5a7bfc35b15b93cfe1ad8ae095772aec1f38e3316ba2d7c5a986c720962d52719c943157621fc344826d07ce461c7198f7f21f22e2435a8f3ea30f2ddc8c2c5cb16e12aee5ad887f157609fc03c8b3307ce2dd458c8b7f06ce23cc0ec868b01fa03c400f494384fe250a55dcb7516b60f9c55d8b7f0d8e2e528c1c4a5093a0ca424c50e5804e17b443f827f04da0f9c4a190e52276456c5ab918184da18042b785eb0f4a1e047b786c916a9456e03c83e71c662c648a291558d922dea8a2c6011e7d2aee241852d22861df43bd876b0f0e2aea89dc27f1286446c5a98e1f04da0f9c89d86b516e215bc2f587a1221611fc240835b06ce2d845708f9111d544ee344826d07ce34345b8511b8d8a2de2872c0270bda2dd45ad8f5d8d9201e41f38f4b96322dfa614c6c517292aee2ab849f038a0394345487f84fe250c43f86b504da0f9c6148a8115763d2c7ad8e3315322a7c2e48aa09eb717ac2b78f7f158d3d2e5588ab90b922ada55dc3e70d8e45a453c8e330bd615bc55d8f43a28a2b1a719c3e722b530a653a86c900f20f9c59cca79163229ea59ac2270b6121fe13f887f12872c944a18b33813e100a592c6df164711142014943876a240e0ba801e90ff01e413683e710fe1a1c48189431a1a17a458c8b218d922aea58cc48322861df43bd876b0f0e3d724cfc7810fb61af24a1c3e704da1a1c48189431aaa45fa4a1c3e70d922afc89d91431ed60e943bd80e50f0e3d6a481cab51a1a2ac22f6c99f0bda201e87f89028dfb201c4a145ed804e267c13683e722aa17b437e8b1922f21a246868f6117e238cc59a4b1984da0f9c7a58b768e7f34347b08c288dfb009c4cf91550e7e25942f6826d07ce45e437e47418d3a135237ecb191e861d043c08f3d0dfa2fea58cc68916722c94599848301da181c590473f804e2dd22f6c6890cc6297470f826d07ce45e458c8d0d21ca2c8c7a1873f0f4617b42d88beca1cb45e458c83e704da1a246868b7107ce09b43448d0d1c662c5258cc26d07ce2dd458c8b251e861d043c08f6f22352c665ba826d07ce2c64719cf3d1c663d0a331c451080519862ff90e50cc2198c2f588d30a1143963e18f8b1c5e43928bfcdd11e7945f64d28292a2f326948b5c293228f029420149a583f216224cfc02704da0f9c8a389a5133e45ac7a95169952a45a454e516ba23a3e241c290f712ba3dfc241910b0f41)) (q (ReplayFast.packedGroup 6 0x5e40c88b4f150a180c07683850f961dbc1d484a4832320b4343819101da0e143f686030f960d941b3835b0ede26d445d8fc1093e26fc23f8f90832320b44d6819106be296a0c8ca730c0614440c885c514fd20de30e8a7e9063180c3008bc28fd70e1407685110d0e0c441bd83890fd642ec5b28b410c020ebc7d3482d85e20aaa0c8c31106f60e243f58a77032214c474847eb8d46135441884de8fc70d7c4d641938dfa064c36287eb04da05e48448b5b1ea60f9c4168689106e2e9c3f18bf8906f1a241f388370fc62d6241bc5c3174120b67d68a870fc62a6a3f5c7eb105a2e52418c12f09f920b637e87eb150220b41789100905b05e41b2880d139120a6178880d84d63ccc15847eb83261bf43f5826d02f20f9c844880d0c0620a44b4882b8b86258a414c687070a03b47c5866d201120368448b4f1017170c5a447ed86ca26ea3f5c193150a1fa62e187e7a11229fa3f2c44507f9064e136817907ce064c3449107032609b437e817907ce1f9435a891b070a25844ab9145075e1e843d287930eca431c20c820300be0ac417889288fcb064c13686fd02f20f9c3f2887b16960ebc306917b0d123e9a3f2c19304da1bf40bc83e7168e2e1c34486031f161f2c336876f093e03b475447e38c0645ba3f0c603184d064e1f386fd02f209b4894868714e629f449b8a811a7e0ebc8a28d0d0f421e943b58765094a064c20c47df8a6240b23bcc44d07f91bf60bc81e68df70eb44b041e783ce009c37ccf9f055d107e70f9133080602941cd41e78d92079c8ca841e8cc3120c2408c0089ef0c441c8837a883f1b1401381e71c3e061418c840306f602941c4839b2266107c7a98a7516b613dc5eb8be317d62f4430085351d2113de3448b5316ae2d7c29686011d1d107e343841f0cc2224c5bf8b6f16c62dec29a869109ed19861f38027083e29bc330838522c22572330c687055e017c89386010f9640843c08f3d12b9107e20f8a7a89ef1804749441f8d0e29e453b8d3f0a5a1a440c88e9283cf009c1f9817f083e1b2410888530df20fcc0bf82110026202c36481e7013a1b1437d87ed06f613cc27e839b1976414a20fc02702fe1b2428886c50cc2004c0208045013a202c157805f083e299c37d837b07363e3c27b46fb8026202c02280410a221b1433c84df09ee1be620f865d055913de0f38041007e13dc3f64661804e0fcc0bf82119d920aaa0b2c077055901662b7860120b1009e02c8165004e250c8bc402782ca4664013816500b22aec7199186804f05948cc816500b2009c13683e710fe084489d915b230221f2108c88d1eba22020b2d11f00b3009c0b28827109e43fc40280591eaa1be439d90e31091059610881651052009c13683e70d921bec37e888310ea3d4c33046fd87ce09b4013816510521b2437d86fd00b21de42ff902110091de60b286c910ca009a37ec6fd10551bee02c888d106e2034440891b0ef23cf2108c16510521b1c013826d07ce08446a088a51136172445342118d9205960b28b230df61b2c0b282110806114437d8e1f004e09b41f3899d132a1f8461187de8fc320b441b8831209620ea3efcbdf10f11bf67c4883a8df705946bd84028423059459181650df608440b2826d07ce22ca37dc165004e016413683e72232225444b888d101a22040768f6a82cb09fc013805903021bf40b2842100ee163400f90910fc21f9c3f187df0fca03b41c281970df63f0237ec18104fe009c13683e70dfa007c03b816582ca2cba37ec7e90fd62cb443d45eb883a1114257848b0805034e01380d3160646622c9d0d309b9050636480d3164605020fbc44508f505060a081f701a62c0c460916b1082198c52e8e1f04da0f9c2f58aa921fe164c37e887b0b6e1a8c594484183f2445a37ed0ff10f6226461d459387ce09b487f887b09f646547b3866314ba2d9437e88410b2619dc33f834d1655164e1788a5d0b263fcc353834b10c7056c130484190f620062ec85c313a91bf63318e1f223629a462645eb81a62c0c54081f70cc6297470f85b10bd6173c2e18c488bd71a246228b3b18a2306c6188c570a620c1424288008b270a4c164865e83ef034c581916b11822ccc13683e7003e07dc0fc90570b262aa487f8b088b27034c581916b0282139446081111912108454082b105e217aa0a0c0d3160646548b5866314ba23045998e1f04da0f9c5f78c370b261bf433b867b0cfe37042db82790d8e0e641a6813d0282266c4318a808dfb164c61b8bef01a62c0c8ca8a5d118209b41f384b110ee387420186c7014a0e641a586fd0283260c33281408dfb1bf45408d0f0d1221022c9cc3701a62c0c3318a5d1c3e09b41f385930cee19ec2db8403088a34a44c191629a532dd45c98b7f08ca14b48ae8db88b2730dc0698b0322d623041f384af0962107408891170d9609b47f98d290b26444c8b14d2996ea2e4c5bf84650a5a36d261bc0d30cc6100c2358c37085a0a9c32f4d0f9e0e218a61bc0d31182100c23580991c3e108415882f100a61d5a5f7c0d3160645ac4608e1f09123e1426e84af0222054c20e8756961321ec5954b0381a62304599827f120617a2536cdc1096229ae07c801e94d318746d8499b9862316c60d918d18ad254e2b58586929f0ec42c7494b8a6a140a49fcfbb0aa9248e34f86ac91830ecc03b883d8806) (q (ReplayFast.packedGroup 6 0x264051846b21121b2444a818d03c603b470f8a070c3a28dc146818506320dec06b80dd083e342468a8cf122a212ec5164a37831a00740c249e587ce279227bc4f7030927b63028a0493cb0e1407685250d0e1b244f286050f8638bc79e8b7093cb28dc7b58a4093ab018420049c986ca271234bd0e50b9e14940c6868700c20f9c20081e703da27243e18e2f0f361a5c84486c905462acc8a18abc939318144ef46979562450c59042098a621af20c8c3030d2e1e72030c061041206440c0884d1263163c2c483b51ec5082636281910411224e1ad8af884132d7c0fcc5cf16ad06463648893032207e40bc82090d0e0f9c4af89651262147430283830f921e8c151908912c5266e3c587770ede1a4424085312281224e44982098d920822446c3110f4f1a8c1a84209832207e444682090a4a0f9c3d386c50d0e2e5430287c90f460a8c44cd08917211e9e0c887a6911b06440fc852511320e1407689c9111a2dfc44ac60513a92236354835b13aa18145748311111a2254702899b16d1275634387cb0ede45ca4e4c6a914060d6c4f48311111a225470289ff133714c47e08daf0ed20f647b94899832207e4292868707ce277c54081ed0c0a1f243d182a30fcd2256247903f0d4a4054703488d89fa13cc24790530d4a40520fcc6c903f121de34390048df71a1c43b87ca83f322540fc8191185205e43b286010d0e223444c8383040a257c28e87c90f2a1bec7f0489583f2173c44a4995870624c24bec51d12bd23063548aa88fc302fc32f41f9832244d40fc8b8701da0e1429286871412081430787b90e5e1dac3f0487986c6231243bc76f21a907e60c8913503f21d941c286870a4a18043dc87930f4e1fae10283ad1fc11d963628b8a83f3064489a83e701da0e14292868703f22ca430087b90e5e1dac1ad87eb13d107e636483110b9e03b41c285250d0e28145bd86050f721f241b283670ed61e8c4e288ef1f820a8c5b281f917091c861c4837a882f0bd417680a68827389c86b41f9825e089c352835080c3018443b817910f101860bc806112b201845ad806103220f9c0fc90890d8a104c3448385082e18143e487a305462d6220bca0f1446180c44b441393c609cc54d8fad070e225a0fcc06103220f9c0fc897d0d120e141f38413132a1f2c3b286b90e42266c10280590c2627240318417054a116c46049c98d8a2e9a4cdc6c517e526563628a2892fb1b1455041f9882607e44be89fc93070d6c577497d8d060e143e587650d721c8459f8063082e116c5ab820500b20a9430988c092d70d6c4f648c185ba197a0fcc5cf153101860bc806112ca06440bc8061126e07e4844868707ce24c41c186050f921e8c151896283f306440bc8061126e0f9c0fc48998d8a24d20fcc17911320e0c4ab81f912c12236362894683f30ebc30186870f961ee468687650f26106414d90c680c3064403081f914122d2c441c611110507e634383e7151e2794308838700c61f2c3b283a9083101863bc819100c207e41fe86c521120e1434383e7111a230430187c90f46220c1518a529183287c5e488a78c0a225e3e487a30545223684483850d0e223430287c90f46220c1f382a3169122361c2868707ce27ec30187c90f460a8c1ad845113d23864503451186b627aa0fcc06103f206443bc85110f4e104c362902100c62d3a3d3c6c51419144620987a70a21220e03190208fd708143f0d14906551e9e343838506b61aa43e487a307ce1b24810806305462d245a287eb15b51446343838508261ee43c987cb0ede03b44fd8a05218e160c25244138c02225a030c19100c209cc34389df070e1f2c3b283e714e6018c8b88418854715c430e85e484e7181430189e080c301840c882090a221a1c1f387cb0eca1b145648a9313ce0ebc031841884131b14861406183220f9c151851106de29f4539806103db0e1c4ef4061875e1a1c3e587b900b21d943c982c10832431c031806103da09cc2e8820885471a1c44641f983220f9c136888303f21f8436288c11306229c0bc897d0d661adc499896b12f208148a287a10f4e1e4c3908fe108260a8a4c1c527173e173c5d348c18fc221de0bc88768fc3064444181f90fc2229c4608b5a92db1b145af48c184da0f9c5ab887b11670e0c4fe48a78322220c0fc8a990d8a173c55048a586060caa44dc6a321ad225e3028603142d1f863f08191110607e413683e71126225c0bc8964912f1a1c44b8383113305e449848979a1a22560bc8960912705e449b47e18322220c0fc826d07ce1a1c44683850fc228245a58b87040a18440318dcb05451f8607683850d0e0f9c68687e1168d22364ef8a8114fa0e1c6864883803a43a2420c0630f961d9420c41f9a1d60ff470581f9077616320c8c19102f21b24420888191022d52420c51d0a4a2102440c52112b121fe02084de90fb21f443f896b0a3e25da43fc5210a4e2e7243ec5230a3a14944b64879967e149c4ac48778a4614944ab41918d8a064243ad0e70735213e5af81939efe29d20c8c191032629d45af8365105a26f2398c7310655212610182ab05e22732420c6c912bd064636481909077180c3008b46832306440c98a7b170620b437ec365138514463018601151906460c98191105a44045404191832605e42a7882d032225a488489368323064c34386fd0ef2) (ReplayFast.packedGroup 6 0x1c7e0bc8830842308445c141978282009c245818102f2065c40583b1096a1c7c3648367105614844018829115520ae1d8885311da20a60828f788e3f0ec484a81790d921c7c29085c31281202e0bc86c912ad1fa62bb8588832f0504013894f032d17b60bf85ec8e3f170c55e46ff8b86281a0cbc141032e05e4844882a832f05e40a083e70fd2202c41483fd088a114484483850d061f2438f87c30f361f2c37f82a31692281c031865f032e0b7419482a490530e141f390890d061f0c3cd82a306ca20a44e34ab384fe0aba405c6032112202a3f4c7e902812a3e2e18a7e828305e4547814112d1079e364887482832a3c0a0852103cd0506013817902822a3c5428ab312d205e424586010d921a5c3448b83141a08143dc87cb0f261e2c7f083a507be12bc7eb8555039214c447b84e516d92ace5c58a8f82f244b454785210b9e4552558c36711dd2aa63508680951f050454788c0954f08842bd81fa951f05e434b89ed0b9e455434187c31b86170c5c28b290bb20c443518367138a23bc113834d111a0e240978ea516c927b630089ec951b12bc8308f9a92e70d8452d4663874a039425a414182f2198c0a0883183ce0846290896883cf1b245c141418cc6079c1f9802702fe05e40a088690421198e0f383f3004e05fc0bc86631062148440185ec90631b240bf88530bdb17b4108466383ce0fcc013817f02f20504331883110060842418c38510621a0c1f380590c26187415582f31d923b1c02285b110b521ee188838f06f520c642b82108cc70fcc412821083cf009c364817907ce2aa43448663106221d45c589690ade0e140f38f8a90eb21d44b9851f133121d62938521177d198e55480270d9205e4331895702f22ca40bf8aa707ce1a243bc838500b221ec309861d04da21d41bd86790cfa16b420f46638d9205e4331895790762d14293895e9077147c290895683cf09b40f3466382f20f9c33183fd0132438415882af05e209b4886466390760c44344848b07ce25841c287c30f360a8c5c286a30d020ff42b580991f1643843314a6f8d4642c2533c6590555079e1fe809921c20aba013c1e7004e2d6a520c61d0546398c7f340278d8a009a51bc3110d3e1a024c4cf77051925de302852d12a5018603085150a3625da030cbd70a4225d2013c1e700c20f9c4c486c916a62d5428a852d146e009c84489fd16b218144a94a3787ce2cfc301908912a62d624cac60312a5262636481e7131201841f389950c0215bc5a98b5f16aa14b44a98b591482184c51b4a418bca398c6374a3783ce018470f835b06ca2b7459a89bc945b0294051801f07360c641bd49ef85e20ac24cac1e716ad26260f38a7492a70a8c7318894906f183c3c64823840a080c4d441ed83da24da34bc385132919ce2928672883f0d6c57341e78d8a1b240f3841f00c220dc4118401131225945ba869718522dfc34684830d0e0f9c8a18f6b16321df4191842112a61ea234bd0890d2d208e1f38b8716ea2a045bf88230c1e282241bc06103ce262441b84009313145c28e8c20906f01841f381e7083e259403c8f4a83cf1b140f346738a2e14744c441e78d9201840f38673211220dc44dc5170a3a2dba41bc3e7106e2de444d8b82906f0f9c41b868713de280c1c1860513e31f243d182a316f927be3438419104f28041c186050f921e8c41346218712188241bca7914f6450c29688370f022b3c4d8c7db112920de8a1852d0f021f6c41b8c6e92871f2c6e7876f0646127a339c67303cd226e8a1852d0f021f6c5c888958c3a1a3c35e4673883e018444a86730a2e27544c48943109119ce0308672912b018428e8672904f0a8c5b94673804e10022efc48310ed17461ad89f08a6f0d6c4f744198906145c3468687228614b47b588230f020c8c3ed85df0ce50ffe113889a84df0e242e887a883cf079c20f868700c20f9c13783ff0a2e14dc5068419170514de2e785369047145c343914322c2374229bc5170d0e2dec5028419a28645843028dd087ff2de42e78b7084df279453c89df14fa2a14413882314f61a348a1852d1ed61dfc3c0877b0f461f6c3c391450a6e39342ab855504de052c05b8e7083cf018444a83ff08322e0c28e802783ce009c424c079055d106603084191092145c5b748498832079c013903905e21bf22e8c30106f5106603083e70a3a079c013807920722c64178918887ff0f9c1ff844508a210645c18b8b16f2450c3be877f0f261e8c8a2826d169e2124863441993aa17445b7848316f610645a245d18d0e17448b091430f0220ec3e545d196e2174432f82f11381225603088951362279628b851d155d26c603083e703ce01e459c489587ce0ffc222845113aa22545648a9313622ae24eac5170a4614745d749b18906106244aca7d112a120c20c8a72912b174432f82f11361106630083af093a1db43b187a30832451402f866384da0aba20fc061083e198a34bcad30b862b2a331c3e70d922a045bf80ed0a4a3dac5ba441f8a4a06344ea81e70d2e0e14343806107ce107c33186c521121b2450686050f8638bc3cd82a31882450c6164663883e14940c689d503ce1a5c03086c907ce0e1429286870d8a198c30087c31c5e3cf45bc46638d0e30ec5268c2b0c0a30fa20fc0610cc60184292869701da0e144ea818d03ce173c4f28403014a))))) (q (q (q (ReplayFast.packedGroup 6 0x30ee1b388eb1c722d8261bc52d143a0fa423a8c2b88be36ca613cc210c0618144fd4c23947618445d84c21941218445a54c01870628025fac53116c1254e1f4895297e722545a44a6b8cf615dc5354141876e12240a084e31f0a03e45f9869d003e0c5c3404bf38aee15cc8384bef8d3e13bc3564bdf889611ea584c3e90a323d843e487c304da1e8c6e18b0906f52f7618c868097a3122427184ae93e32dbc4a78b7f140627c41f48b44975f2e0c1ad8ae293e318141c18689211227c25b4c5b30b5e2d0622a83ca93e3209c4f84b258ae62c9259cc38914d12656296904b143a26545284b359f5e12ba402c5151009198e0bc8662965f121429a82ff0a052cb629a86bc964b26742d9845105b218fa4a5c48512952c261c48b08964313bc6fc44138622104a42fc4ef10bd2c2630b85e50cce1afa565c4e91bf12af65c9860b14112ace1c187d0951b316c3058a5694d30c4434f841292372f7448d8bf494ab147428a8bdc9493007c18b90b09483117c8244935926a2f2c3088a549437072481646638cc60ec420046638cc610024bbc7c30d1e18642988fcc926b18243058a1a923714b48b6414189120502417c82f0c16181c524482f989e183c52a45eb8baa2952069c5eb01a610023f8c51f0a2a2ec2069c7f101a620ba44fc3831411217e08084b68fe3253c01347418762198e3318f77157917ae36486c501a617ac54046ab86ee0d322f5c0d3172a009c06981790bd60604355858f076e0ff442f801f01324384559858f074a1a2448d8b7f12ca2d2c504883b08be410a2f5c5eb01a6009c0c087410fe11e96321865e8e83122c42f83b1096a10b40178f788bd7034c20e85eb212a1fc22f5c0270916107425a80d302f2217c1f9817f08e2029c2f581810e821e9427d810502be055400f882b0d4e394c898889785da0982415c229071e0d2a3d2c48b083a12d442f83f302fe11c405385eb09ca044400b802b0afe20ac89882ed04d51d0642f81811261034e36280d28e7f0e0c50347218706280a2f6c383040a17b22f4c52d113d0506271874081a71b240a080d3080116ee2dd85190a2a2efa2ddcc250a3e2ed2285c3831269034e0698a850b76142c03c802702821cfc5998ab3120516de08084fa8a1716ec013868901a6050459983e7163217a423f867f0912100c05280a308d62b2c6e087210b6e0e6c1bd826d228a1e943c08b79131e142a2dbc6010806114433f867708fe387c1f385b708260e245208a8c8827104c1bd47218282009c2018451091219fc23f80d30e4242245c54721804e050406987211c3e0f9c4bb83b1112e0dec1c48a8d0c0a28fc5298a6914692a363e190d916111c861f386b30df20ec484488970e4229022f4cb190d120f9c5468b8b0c0215bc59087b90f8638bc5bc8b830bd2079c591c20514192c865bc851517052a365918a8c96330e0c5064a41961214545208c40961329046164977985630ec526897718992c0e351857b0d012a361d884b5033a10b237ccc2b0a2a30ea2ddc0d302820f9c2dd8601224a230434487c31c5e2de47b78b828b77050406988c1004e16ec58186f91715263e29a852d1819230638f8c250a36266238fc5150a42263a2ddc02701a605043318b8a89ef2a2c28c8aae81a70504200814109ee007420180a301a609fc424818481a7050427b840308a2028c0528317002e009c0698b331c3e23042dd871f14fd28b6713837a918329f41d88f768e3f1c7c71385b08b6f19ec33b85b689ef009c0a08b3311821cfc48180270282230406986c9151a2c0c2e78a7d16661cfc6e083b1096a13dc516840289ef035c27b48c1804e050459988c116462b2c6e08b3306ea240a535ca6b09692b2e03a83b308592af61d88b23085a100c03a8abb82ea382a460c02701a6050433188c0951b2a3449e851b155d2a3628a8521127527261ad836711b5034e0a080d30801229e22f8554904f18845a2851916dd188628a851f168517a6338903a81a7173c069426f8ce2079a069c6c9004e17a40a0826f01a6188458188a720720bc44e446218d060f9c3108b7116f628144f68383100b1f0c7178f6e8c431a0c1f383b12112225c413835b06ce20142968a8d070618143104a8d876223144c4c101213918864a98e910c422b9a402ca0316fa2b8c1c186211fed034e137802712c2201433180d3105a4422137c02704de255c4538b710a2a2dea4abc95d0a2a257a453c3b1164909be137851516e24224280c5c316e509be359868307ce2dec5b783b12112225c3468b7d0ae20a8c4a98a410f4214041374897a28e2622415c31120ad1c7e2bd871f06f619dc1cd85b7845a16da38fc01d062e42c41bd86a3073517a62e7814108020634013871f0d92200c2f4894f10560d9c59488ef09ee123407a84b4906314d4604482b88420aba414c67d06f5200e28d852116dd1c7e013818d0d921c7c70f83e70cc627b434183850f921e8c151878d0faa200c6378b7b101714b45b848038c262e141b28b29166a271238fc027031a146c5b8866387622c8c21684030132028c03d8015030917b63dc81e78e5e1e4c19586630b09065e2458a8c828305e40a081970bda079c542896921121a241f38385169e180c44b8b908bdb065c542802707e6065c0a0871f10d217b238fc71f07ce0ec40bc86970d12425450688a71721) (ReplayFast.packedGroup 6 0x1f2c3c0899513aa1a243e5876f06b62bc458083a92145223e449888f15ee0d6c5f0488f944a223c1c1896b1451223e344898317fa223c5d349838d12260c1ad888f15f5289653586110c062892535cba30c0a283a449c89317d5106620c874181de1d0453d8a7914d61df45408a7307d2450a535c76b21460ea4539474182822a1c54a8a9d152e0fa4296845f0e8110660778419028229ac2dd8c490d122c6454487cb0f02289c5bc4a898b76312434487cb0f0205044cacbbf132a30946e48c4494d731243448be117d62ff45148ba70706223a51dc4831b91284e00b83ba916700b413245018a02147c28a8b9a8a032e7428c8bd688330c44077858f074a22cc4ea84191f0e28b451d8501142628f68518e31144d14062ef85009477275450a85df16dd22ce34480ef028222cc5aa8b5b16a627f459f83e90c0a2012516c5731fa510661c18721113e27ec50083e90831284e61186030c0a284a513c4832015285651386030c0a2852513cbbb0c22290a508c577120527c658c8a8493c343142ff8605144d1f8e3f18a5a903f01d41da881e93930c5c1bd491b92362fea489c17502e205e42bb8e0b1226240a419c51d0a2e3092077c17902e205d40778549013e24c2077c0ef0b1e0ed47c39089215a20ca4cacc2509062faa4a9c87110ff2bb41ab89cc90e30d941ad89b490970d9445d483382ea198c838887f120503be0bc80ee904b0d944de47fd880610a2077c0ef104a212a3fcc3cf0ead1fde28b91368d4f21b41bd40ef81de05042c78833076a21b4481801d0aee125434090890d4d03be0a0858f09e60ed4438884b0032045c02280430082150c077888d0fee1fe43fe85351b5d212e425858e90e305042c784f3109600fc0208871033205aa438c041007e05a2425c3b510131fa448144f78a2a21c214fc093013e2ccc23d842482830fac14f8953076e05042448d310d3a198c4814141853e0ec44a986c508ea12ac0bc83b70282150c27b884b126a11943fd8db5094e240c331869b0c720f3c6dc86171011254e1f5817912a526261f48a7892a7050414f83b1211229ec5398a8f15a6312455c8acf0a5a254a445c52d156921c6759852b23211d0628a85552256141a2dbc4af0b6e12d214fc179053e0fae1858f56853f222c0a08bd10d8a1d0427b893510e212ac42f83eb08ea3ebc25a810b109611946d2855518ce0f541f187871b5632fc3c68de91de201440628db319d23614206829f13c1212e49a898910961a6c70f8b2490972a4455b884b15a126265558a91156e2b44566852b12a524d6298852d15451d063628741213a3894215810b00de11ec04f8a6b0b0d222e445858d091212d408580f90aee29ac705809b12271524848427384e63082448c147097d13de5578aa515162afc27b8ac107d22cba447c3e91009222e4c484fb166921c628f8515151121be51f8eb3146921b618b8319003d20f641e835906c626d241ec8db06ae22ea410c9c915da0d6447b481f907a10aa3f8c0c108f518863108ae28c470b24146462186b223b21aaca2d06a905060bc81408bd70ec41fe43eb8a86207c5e841418282253c2a185290d12163c1d2881f13e217ac31084ab07d616ec31187f108be222c51f47f18d120fa4402904b07062962311c689143e2f3c1c18dbb0f8d0fae1db848910de0fac1c1862307d2412c4ca88210ae61a8443846218c42312451d4621984e18822f5c68906de1fc443684ab0bd62f3452b845f11170e0c3e3486d991230a240fc3b70a8612242948e010ff6138c25880f9003e198e18b85770d0105062c783b1184e0502255c9350c0618142ff8a1c8283163c1d889f10cc61a24489888b147611d440f8c0110da147c3e5878b08be1554298886d0a3e0edc1d290411fae017c0e281a102ea12ac25681410c2e36dc31c888f0d364214524488f9122301c3508a488283223c6198141180921b61db83b1176a2ecc43681410c2e11945d485311b7236d431c84a70ae61a6c438cbdd1491207e1d886890a2a14b44388383186e412c30b83e9143e207c0a08465142224fe348893f0d7921c628a87b90f861f2c40287751b861e2c1f4852d112a14542aa8465076221c45e78bc702822eac34884850d7a12f430983c1133928ee34486c516322de440283e9169d222e489858f076227c434487f1185228f46188c2f176228ec445814108c60e0c60187c58f9614c43e24a3d8d1214b444f87cb0f16229c1d88bcb08ca1552489c58f07620e9431089f090df21bc48983830baa28f2489c51f0d121f2c3c588a70a620d9c2ea89131c723012437c5d51765212e1f48c2a8c47175450e43eb8a5a14543468689031a20143e187cb1d2601741f483eb1b861e2c63785550aae0d9c30b8623016e21bc73845eb831a1fc42f585d5185d17ae34686890a5a17ac1c187c30f963a4c8168dc30f160d6c1b381a718de155416380b7071a07343a287028c4332244258c010d1218843e5878b168630ec29888a6997715c430e8d771fcd212e28a852d10960e0c4fd83e908be10547ca8554909714b428a868d0d12063440287c30f963a4c02e83e907d6370c3c58c6f0c4640b42aa83671096119c7384c89a112170c5c64c4f989e30bc3028a3c989f17fc3058a3a951b2a3430285ff14b1312662486030c0a287a624ca570c222f3261fc67b1f05)) (q (ReplayFast.packedGroup 6 0x1fd25a1c48516731f2c3c08504966715ec11085b292e71dc46e184850a6a12fc360811d19d51aae70984be8bbf25cc466426f8b9e09bc599851502822bdc706868516721a945428b190f961e042ef8e270d552ce63f5826f1c720504706886f90422a12137cb330a2a13fc3f5814115ee38343428a8516321ee43e18e2f0a5a21bc6e2820508fe19b41374b3582822a12599c141165f05e45bc4355826e2db4560838906a92c9671c8c1a96030e2420947eb81de05045c587eb15eb05045c14a2786061a4c3d447eb828228340a08b9502822bd457b8e0d02f227c4342851d0f861f243ca8e2f144e1fac55c4afb8d4a394257bc60f0c02295a4cac617132a398c2f34af582822d7a568cf3f14f12b3613686130bcd2ade1e085ac8f3b3d1c20a4141828203bc55b8b7a893715bc34284810f3a1e3c3968fe109360caa560c691090a14d47ef86c0956f05043628ab68e431c8453d4abf89ea1ab255bc5cb17012ace03a81a0954718646ae4a6989c63e1252acfbd0d8127ee51583831269215e3628b888f2327ec1c18a728e831b1451945df8a5a14541bd83891d2619a46e2446388c63f5a0a0c0ef0d8a1d045c4874101de1b14417879102f2050434e8b7110ae29f429685150d1229ac3c685df0faa2d5c8b6848909c63e1407c810b14922e120a0c74101de1b14417879102f238fc0a045df8d0e177a0a0ca5506162dc45ab852d08ca15540a087868e8303bc362882f0f2205e42e58b771c1a1d0471c86850d8a2a0c5058b5d0706177a3a0ce0d02f21b14077882f0f22172c5bb85150d0a23d45418b9314160e0c10287c90f721e543b58fe1074a2f443a08b5c941313a435645df8a2a177a417c82f0bfe18143008a4a8f231b14077879117121e4407781790d8a282472085e9140a2dc453e8acd0d122a8a504c5e916ca29a45b847918d8a05e455b8e410f2127fe1d285848f231a143c88a8316d6282c5bb838315691e46544879113fe28045608a088f232a243428ab30a3a14545a98b75157e29e442f87d5040a0e943c88fe095672a245598acd0f8638bc7598dc5144e11fc54e8b50959b0e0c53b8a8115831a447598617133d2ace55f8ab314f1210e4218556956f05e436285cb156d2afe5b08b750d22185c35e4ab795122dac5bb88f5090a3acc3be87810eea1f6c7158ea516722baa534c691090a3acc3be87810eea1f6c75286bd0712185c5348ae91c5623ca55ac5151ba23aca551c5e9170e2d945c48b710d22185c28a8892945714b45154a9d82022a3e27784b0921b14b4298890c951314b45fa4a878ade179a535c3831409295628e851517b128f679e8a1191a617924f5c0451d2d244e16c906890a7120481a48518d3212fa426c0990a9503be0bc80ee903f028c23b451186be236a20cc3e71ca905063b48140853f145420c4141903e4072077c141053e03bc42988088283144414f80ef028221344044511853e03bc288885110130c2c48d88088547120c28e830b05461df451342a38ed60a8a288c52d0a3a0c2c48d8a270efa1dec3b58787214615541d283e108b6161c6588a108547207c24f429f8546383453d8e0d0546050453a85110d8a0a7c70683a5054629e43fdc51d147914462888b450282144459f851116860504280852d22ee289a288c1410a222d545b783a90fee0fa45bf451182820a8c288830b1226246c29687fb101126c6296881c922705045a9840502820a8c288830b123639041d4845f0d8a3e1c23a891309ea0eec6d149138d3a244c340491b82120cc2447cf751c45207e072832e8a2329ec53c84050a02144454e83e90d8a45a2288c40504e61442151c31d054520761d4845f1c76428a402c77d0ed6428a2e8c53122d90a8e0bc82a3111e17441c1889f140220144fd83e920961b145054805903a207c40445d1a11227ac48d82a30ba21a2425581410a021e343ea880516e617045bb4805900a14b41f48bf28ba327ac48d82a30282207c4d88a6b14aa1744428886c8ba31a243e1879b0ba129ae34485150f1a1f2c3ea87810a2a14b4513889516b10a7e40f829f1422161a52ac1410a3a2d4a48dc2a3111e422436281410d122954255891a94ab207c0a08a5512362784627852d144e1fec3be8a110ed6161c512c3a52145246e52a878d0f961f543c0891b144e2dd24d8c6b313c2313c2ff8605144e14b452887811361162e509858a942b1b145c049f38a462ef24f5c6c5111d0a8e0bc868902821c844f58a150a021f0c3cd8b7f05461c845b786890f961e042418dc916890a8e5eb8b9d07d20a8c8448be493d705e440f88531011275628f851d150d265630b86930d7925ae30b88938f1a1f5435e488f82f203ba445c5290aa91d06075901c8ba328045b98ff70c3a15c46bb450193aa1402077c0ef0e81144624183a908be174485183e90ed2222c7b94419a32240ea077c41901de14422e8c3a908be127420a87630ed914460a0888f13aa174444983830a2228fc52b8a1f0a6f120c1f483a9227114461c185370a22120c296910b0f12229a288c3830a21224e344896b18921f2c3b78893176a0ea422f84a51fae410407281c500bf017c0d0496b92d6260e1ad89830c22180c4f9498395ea18144f5496b86b62b84449c6890bbf1f2c3c585df0a5a45d22e8c141111e285444983830ba22912449c9d50d12) (ReplayFast.packedGroup 6 0x10c04e809a8f9f00c43e749b9862a007a2f5c44908ed066e1c589b8813f0b641184041833606740b6401b80f200c4020801b1f4617ac200809f02ee1fa400f401b8d92006a42dc10d17e5006e5f0801b14ce0bac018885b180e043468d87e914d9216e25684fb16121a942c4867d10b5301e7c384b09807147c6014a67808201e4533806d05562fd64d28bf50cbd301658e838b15d9300e22f8558980314c46034bf59e220a4a00dc01b05560bac5f081010b1219f433a885b8aee08c442d4bdd803e2fd45ee845890b7216c5844bf5803e05bc0534bdd82ee150a00dc041003602948be401b8082006c03680310fa62f840808bf5096213b45f081010fa600c4036804100362fd42588e3920063004289806d1612300c0b18bdd025a062a601c159209e0d2a600c54302e6152a5fac1011b82129c13c80a703a605b25f9d03d06620c3400f4be1806201e41dd4b3b95d218745734b379676187459b46fd8dfa29ea020c03114ce15d47be85f9208a1b247d190030502010404f80a31c1629b47b3903d17c213ec07090570ff92f8681e87fd02560d2a5eec19b01ba058a020cfa300da1f4c8358bdd00823d0468d404180823e8c080909302c52f760b980a694cf3d345338bd985aa45f25ebc6a509220c54340487f8a0221fc5c14bcb86ca2ef62e189c680cb43242a48543038201925d9c07908512ec6097834a975703fc1994ba98cfe0d32585c4fd1f2213ca583c68921f524460ec8568921f1a3c583487f961621fa486c90d122214d44874b9d80660eea5a1ca85139a0d8c47b4b3595da27341ae88f6965304cc7c74b0b96f214b45c14b0986661ff2569c25d04b2092464a4aa3907a26b252bc69f1361036e06c80db0d01234e34688d29493026405181e493630c541a6485b869a3a9c1cc45c590d220442e2885a907f21a4408835f107d21fe5a78b79103a2d7a425c367109521c61b289ca8dfb1bf45c1429f8a5a0a7a415ca7b14f229cc4d88a748137010404d839906951ff62e487fc8fd705e43fa87ea8ffb21fc54247f5850621223f5c5750fc70a0c3c7c5f90bfa11441fd45c990e21f8a275ce0308510fae35085ae872f34b463c83db1a550d5626d8f1709a905062e7814083ab087c83c414181de1b2427583eb0b9203bc41787eb13e22e7418881750282408c24481790d4a415c0858c75149215fc0b88199033a18e47f9837b071e0754200835514ae2b4c62d8c57040a2a8a1aac68516522ea45858205147e2c2452c41d583ce1ff20a0c3eb0fd627c4417868503aa05e40a085c9173a0c440ea81790fd60fac4f8882f09d61a145d48b3506aa12dc1d28fe10f2a1f245bc8519169d0d561f587eb105e07545ce83110b9205e434289f117522cd40ba84eb020205c45a18355095e1a8c1d28fe10f1e370c3cd8cbb172107562e48b9d02f21fac27580ef03aa04040ec84b1096e068443483b3084605c403789030ad215341cb80a505f61d5c02981db843e098a0eac7eb02ea13ac0ea81db034205c4778813718e623da0edc1d501de17243f58b9d02f205d4275810b02e2067409b8869120620ac0f385691d0e10a20eac0ef0b921fac5ce831102ea13ac0ed81d5026e066425884b70cee0ecc3fa835110d201441c7890303ce08b43fc4ba995aa2ae45848a92973b17241f584eb0fd62e7471c886e973b2e747e3886f0202059a5cec0ef03b221ba44fc89f150113ae07786c909d52d0e1888b4297371a3c60b4b3593e22cd25bac097012a0e6a567ca53040a2b3a5a1c67706a905066188c1b02822f32275c5c901de13ac5804b358d0a2c2c1028a35147e050628c81408407081410189aa96472c8c5424b299a9a35642f18d5c9617287c1028a928bcb15bc2f243eb87d6172252fc5bd18b125ce348897286ab2d3c5bc851906a9250e24184811809172607786c912860c441858b0b14be1724888494392862c9636480ee92872c2c417832d02f22ca43428a8316ba2c945c98a0b0706145c241868d0ade250a594c5c916152c962e48b7680bf039402f4b0b8fd62c2a58cca59040a2b52585c0ef0d922c023fec5690a761ff2580c5cb172d234e348869315fd1fae36380ee88df16f45c742a3813215320f3c46f08d2029a0a0c535168503be07781e716f605040f380ef170d05060a081e701de1fac0f380ef1616234c0a081e701de0a8c71c8b0115632ac453e4b019eae0a8e469814103ce03bc0bc82a304de27b43528683140a29f45b883830d1a14b45808e9291a7079c07788d3161714540bc8b7091a703bc4f6817902821a0c0f380ef11a63d5c0a081e701de05e44f686830546234e53e8a6b16ca2dc45448b4285472d5c1518b708fd70c44185826f965229f20a0c1e7028203bc5c541e78fd6079c137831102822eba3f5c1e704de0c2c53d41e784de079c46987eb062243d23f5c8d30fd6079c1378311060219fc342814115ee2c2c52b83830d2605e461885150a5a3a4c2f687b906720d643368775124a12fc59247eb91a609bc18887eb03ce43d2469c26f03ce0c2c5404731840a0e0c3988fe08bdb1a142f641e78b9e079a283c5e511a6141a0f3c141141a050459a8b190fd615bc300826f060219fc342820503ce1ee428a8b2e966b09bc1858b3484df173c1374af58cf62da2137c26f15e92d8635090b08feb05d41bd8e2702e2))) (q (q (ReplayFast.packedGroup 6 0x21fe1678fe490df21bc62d8609179921be2ff8603179d026e2968e4280370284051863e8027306c00d80130136064e03c89ee81371b24009809d0fd230dc0c983b10b0e19ec25a80f90136007a0c9cc370136064c2c74869a3260d3a41fc1311ff51e961b38a7e8f2314744474353937230820c9c013013a1fa45fe858900260e9461b801b1e9a24c433a867d01ba0d4c43f819310421fec568472182560d421a9c351069e09ce1119192813b0ed42c7401380361fa400982f1105a42242c78589056215d4018806d0d92027400c890317b22fd2009c6c9002634ac3f48f4d01de026c5fe801b00263d343f48d2b06a642542b983a501de026c00f8a6d01f2037407082730b8a13ec68a80651f1909ce71c8721038a09cc3b0c6a3044e2da2139c86910422a2413986b50d6e227c2ab87870ec21e4422f841507d2262450042738d0609cc413902c8e4306840b186ff817601fa04dc09b11110d4e00d80131e9a03bc684809b0fd234ac1a98dc1003e03e425a87a5074a38e41e780ef1306337c0d081c50dfe27c443746ff8dfe1ad435b872113f6155c3c8878708be1d8420a85c31312281a37fc827107e2d2c37f483f8d061e343c3883f0b862df23d2c7a505ea3452684c013003617147a68401111234ac3f485890cf604042588e39079e260c66f826b17bb37dc0d0498385ea0bb45ee4013a112004a437cd09141909ce4c182728027004c2ef4821975e29ea2efc3bb0b1d171643788210bbd0d4e1fe840102ee382a009c6c900361fa42c7802d04d6099c165823705ea16242ba867d006600c400980ef06a6171432e83cf0cfa03bc3ab84fd0b8a13ca3d2ccdf03421e9404b8d149a570edc2c74d298b12346e33e8675069d2f7632e865917b9345603f8d0f834206c40f2486990d22e0a66fc07f1f4a337a5cdc68d17352d0e2d38680934b120c25147d183860e622e2c12f1f1a3c7c0b1435386a629240d043539d5a029a013c6a30b65006e00d87d1004e38344d240278fa2006c01383530b8a0ec45a145c5876210b4236842b0fd642a40694353a112009c00d85c50ffa212c04d81010d920d4c0d084b503a63436245848d03150d4e3e8802700361fa41db85c5003e03e40d080dd1a1a02941758353055a197c7a68ed69a1b464c40ec23106951716013884b020205d484e83b70fd2171400f402780361f44158802700361f447a682eb22fa0aba013c81d0fa2006c36487eb004e25564aa8428804f42a4013481d8fa2006c4d286c902f22072627c65d085130a60d8818a8f4b29241a987a4984b00cc08b4c01931e30046124bfd82ee007a5fccbf90c3a2ff24d2c2af0b1226942ba885a8b1715dc2c54bcb86222bea5a1c2af0562163417585770aea0a4a42dc2af05620bac149483f9512155a3e8d0890fa22d0c0868e49107e216a5a1c7d116860ec461f8c4e96871b243e88bcb168638e437e886993e22a145068b4f16da1a24308851f1013117c3e247d1a11234343e886c9141a20240778f1b185120263e886c91a1a21a42ba88090b1934363e88f1b0fa22eac288c511136a0d8445d451186d214423e8c6c90fa11fb63f68a728fa31ff437e8bcb16862d7c28e8f4d01de2e546868b790fa214a4298905316d934365ca8b5f0a3a14b43e8ca0d0c0a1f42402c80522852f2e5e5913c9a132e545428b91163a2d3c5bc82710d1218741f485191f253396080903690b7043484e83b710b5338e31585f89313227c3c8838313112d2e30886051695309e3508f6c8fa32e545af8b91163a2254343837f0fa120ce6e68cee901320242ba8ce310663bac4d28c2690670ed41f383f714ce0cc40728b5f170620cc5bc4ce3853a0eea5d3cce317d6147c5d34ce38a3a148c5df483390663daa66fd06d0cbd0a76019833285330a646b88ce50536353a14cc299052e0a74671429999be0a646a64a03937233a24fec9fd0a3a280a678c51d0ab12cfe28e851f167d33be2d883eb1c0933ae164828e99d3123c82a4cbf85920b3c2fc4cb185920a2a40fc095103d328e0dc8136992b33bc0a6814318fd32260dc80dd026931e61be8ef898eb0b4c1494c738cfe0cba633c351069a06fc09b4c4f896a0404425490f8d82390c48742a3812a0a8a61dc6891f592e6e3488b9a8037006c2c74c2f825e2bec7c68be185ae08c2425cb43109623341b489ac95770b6c321487f9852283223bcca31afe0f5c6c0409d9c16007c23b809d0f4920ae6f28f1d0cbd207637e8501105621fc4128365138226ec617881c8037422400d86c9186e006c3f5806d17c20ec436480310b1219f433a8577157611dc61d82ab06f60bac0b88f19073608c41a84c3b854e09ec3d24be180361b245f08c379e9a03ba617c9c30a5a270200dd089003530ae35189b90d0130a66148b5e8337066c4da4c2995da2e0c58e90271729309e1488c071ef9308e53b89b186ca26fa412c82514e90bde6bc8d53052e35d2032c097012a0e6200dc0310036019405f807f05ee027416582cd17e61624498867513621ff2610c6a51ed9019600d87cf0d92197c0328c1ba04a1622032c0311e9a1ff4836809b00fe0ec40328588980f17f4317828a97e7162433e857706622c2607b801e80cb1f3c01887d30cf619f42bb8f1d003e027c0328b0b0ead019622b817700c9299e186830f003d26e618989b88137) (ReplayFast.packedGroup 6 0xddc28681c305a60e7419f83450d02168c7fc50d39dc23322867c7131c1e0cec09350c9801a0852863c03f018a029a862c55b19b142c61298cc6a017069c15c874e9be7016c15f8e889ba3402c66c487f810a10cc2188435086e334c66a8cdb19ba374443f8df31999402e217812f2016335c219909b8796334a805c42f025e04b41e58cd3087e402c66d4ecd856e0af46668ecd1995424e72c8cc6a12305842ae81b71bd1423e0d181a51986056c26480dd026d42161a18cc8a0ff407c661506785c63f6a82cc01703ea07cc66c84c507960264029505585c6335a829d0ed19b1412e7799042a093095466342e387b60f4c6358cd91de6334211dc29704760b8a822d07f00a5410e1ea8cd087430e847f28cd0a07f016c847503d80b601746658cd5088a3f5281dc23b198d1f9620e87e483d302d40d481e8868f0d1c6658e850e2e1d3431485dd0bc633542878e1e868f114c0e1803f05a63f541bb80c30a1a33140d28cc309a63cc47e38347191639e20f4c64d0b2e091415b81e900b600246658e17042a0ddc16982950e2e0a3c3a685dd0c5107a615b803b0f823a540f481ef052a3ed46654df3836e114c0228df31e72029c66b9035818640ce1f28c6a9be716a466482450b220b6c16a8633199e332c74287110e4e37cc66b865520cd40be1278cc6a04b132466c501f82b6336280ac4492017156c2a55009847a331a802c6bb199d3fd6325864d19ae333416686f09a3b133466c439f8b360e7c22083c69a33134c685c6bb19b5322e03681a094cb12c471b811a93c7278c65983db1b45278e1e983d7197924ce4728a7306ce2d3a462c37f060e3fd2441c40f06fe2992265cae507162c52262c4cb098a1a0241dc8c511ca233447688ab11ce20ec441492f9916052468e48c796be25a40768a84918726e47c648a99152230c49980eb125d230e07380e913c522a646388a901da230a4fbc5a91fc5103e1c1837d13ed10360a781491a31101e2038d0b081a335a203c40f080e33527fdc145024d3fde7e581669fcf04bc2794119806604627f2c02d00a51f6631587d8991f095412e8c8e928306ec1bd48b1916225ec07589409fbf3f4c45d492b8a3a14844954fd3938607244944c6d81c2060a4d6c9ad10462712442c60d0f1921ce4398c6d11093f362c483b89553122455444638a3e118a7dec48301d2127a508c3e90c06284428140598d0a01622d6c6790cfa16b2134c22704d13e4e7c987d48837018c20d4d9f87ba367a282c4850a093ee633c90ce8b07331c2c18cd09f5f12b41df49ff844e16cc33e834c8cdb11fc33689ff09693eb61138fa385e2098a4ccc3b121363e0a4c0c2cd0376029a4bcc9810a3a26624abc5210a3a25e2401c80312ad3e7e7a7827f0d4d3d3e0c0801e9dd715d41418f4f1dd611440c083fa9f2b0a0c853807d855e02fc03e4f93870e14843c64f9188ca2aaa4d8c9b116d93e3e2878dfa9f13108c79d4f7f81a6144a7bac98101d6251a7b9c2ed044609a27b6c0bf03412a1e05c8a868a0f180c1f485190a0d3dae349838b070240427b2c5790bf13d8617782b09ebb08bc0f9832c9eb7131c7024f57891612c47aad0b30a253d4e00b83bc9e970c341964f47876212ba1a9c353003d21fe22b887e9cb739641278e5a9e871a9409784da8d5712043488ea50a621aaa79fc4ed096d1bfe01486fe9e7b408c2708f33806612ba716ce23090238b278bc38b060e0dc2788c485203d3c0609781689df3185c2f348cf8d0e1a244674edb85ea08c4671c57919c53b3e3158f349d6f0b0c10c4ba98cee2ea258bcb1707162b9a759c2d50525351e12c82550492351a756c6870a4a1e32754c63f1e021902753c9d9136608144d54e9183fe08045644e8f8ba6314a72cc0231cb13a1e16d863e9cfb1c143944c7f828e053c63f4b4b84862d2a73ccff30515398e0dd83771e45396e75b82e09cb3093c0234e55812a028c23c4e4981be04f2720c3e70a2538fe00a83bc9c670c1c1b94c6d829607144398c6c950f0aec72c8a868e3333346638719199538c602d82b5052e396a715c2b505c9348619b8d209c4b031c23d87d308ea11142154e1d86ae29ea6eec1c11bb9386e0f882d1045d386606a8e7d0269328e06e8ca29c1700ac70d4e018056045a6f4c0c303c9374622683d08023002c00887c09b9314c46dcc8e90392256a299c61b0a661af26d9c0d5027136c656d835b14e536b64dc8afa9b5714848164da58cfa16226cbca67003e03cc1974d858fd2163c198803301e6007a6c0c67f0cf213623ecc5790b5d1e663cc87d89aff36fc13144d59e72111c26a40cb8362032c73d4d7b8362060a36ec0c7007e070c36e4d7785a2029a6bac1ad1d9d17ae063855b0bd535c62f990f29ab315d42fc4d558af23d3a6a6c31106a135061f385f69a7f147c86d4d31860a0df41b94d2d890212f268ac73d06e1342629284a499bf19f433a835099831da47114c379e9e0a0c414409f8b52027a543c2bb21dd1a5e03c842a8bcb18042f246738c022a1a030c67300c107b634b81ec8ccb1a243324bf58d0a3302372c0390dc91d5601c875497b30cdc85a4bcd85721b9c368906696971c4c36c8047000a0852236c46d0c560ff2500c155191120de342883693f715547dd86c093130bc4135498380663884089489f861e0cba444c4ed0961)) (q (ReplayFast.packedGroup 6 0x331c6358023066a41240d181b1198a02bc45e90ab19861b64099812d0e0a1cdc0e8836d0a9e2d020abc09f044e0cd482481a3001a097c0dc8cc5198e330c3a28cdd0e72059c0ab86f5024e12e40dd8fe3199e05446694157813e1d1466e8ccd016a331c113821f066a41243a586d10e32333c0ab8f372196332c1b78dcc8e33333405183911d7e2aec32285dd05ce1c6414a8e288e73068c71884b9024e1bd439c836d0b8623c2718c0a3037a336c47484bb07a2334a5a0c6a909f6336204fc1b91ff6027c66990531681027e7188335001a331404f8cdd198641240d19059067e333405a82bb0c9a051c76c812705ca1b4437a4b419c620cd40068cc5013e337466181a308823f2419f8ccd016a0aec76c8b409f9302547e4409fa08a027a832c14918d5414e661800d2097051c6625045812a005c0298ffba02a3fec6615015836233127fdcc6b028a06ec45e4f518376333a77fc023198d3b660e2811d012a3b64774c16700ad3b6625c8ebd19a612ec66d81c3199e3b4e0a88cc69d7b028c1e54e31812a02848224e1584b2333204fc09f19a6159404a8fe5208537de0a78cc5036637d60a48cc29bc71104221843d19a6342e66d8f5b19a91d160dd874499d3110c12f8ccd0576193405a8ebd20c932de19c8cce96831d5456b805b0016332c1e38591200522f6635825d199e0ce43a28cdd18d602bc0d18cc70046011c36a81bd0dda336c7fd84b9097627dc6694783837a336a3a2c1bd1a16333a39ac64d05c91c2661083ca8c370f8c66845db888e167e1f28cd68b070b0466e82b5199a094467444078ac2332c15986f119a6101c2b2c3dd18d5101e0f8825f1c36101c19f4561856a0b046668cdd019a112c763433f818a097c165823100a600b484a802d19a2160c6638cc3001a331412f814704aa22f40b383df07aa335c66985a91baa168c66e84c7098a336c19f9004880f097c6f080cd0596101c1188cc70b06425412a89c4880f005c80f8e728787032476c436b87b6334a0a8c15104270f6466b41f5800e04820a8c339001a33140a381a502a233240f5823d0586084c3898e0f024e12e425d8cdb037a40520a8c339001a33141c4811d07aa33446f0823904be33340ab81510cfa07d468d833113d2296c14b820519962b941688f4d0519055e05a82b90672051c0d2829505523b9c13687270e461ca439a87450e0a0dac1c681d1039a0c9489185211ea1054611c8339028e16240a88ae50b96173c3de836d0e6e1ca20a8c0b504720ce41c481a5023a089c0a88ccb1b9a0dbc1888f37069e1d2434f8729217a1ef20a8c03d052e38c41e18a0680430ce4661400d8c3633442cf802102ae176c203800d02a1101e668844707be335a006c00d0366030c01f80a704463ba20a8c02102ae0542010c02119b6424466c420b8ac2152a010c00d080e333c661802101731aec66e4021801a008482c809e804300342038ccf04be333419c80b8801b332482982390aca3364779878319a638546fb8ccb0042331c2c181ef1e3a2d042c884cd1d0a330c387870904160a5c666833b00191e0e8258cd88e170b3c13145658aca186e7798cd88bb700b4769456599b2337430d8cd11992165c829823902c2331c2c1907507be1c5c66b87830aca176c3548cb68c373344322864b19ae33642b28de30b3d02e605c8cd8880f186c2038cd305c6335c6fa8cd88c3700b466884070b3f0f546694407807e030c0da82d7014e111c66b8cd91de60b861ef8cd0841b3bfc093400d82c23bcc84a800d199e06d42b38de8801b3bcc0b0858319a2031408e83892096334c00680570972097c7028dd50696109c2038af2801b331c12a80c5001a015c37a825f1cce42d466440b983560ae405c8c6b01623b840a4825719923a043a586d1071a0b84172836f052a19146e68ccb00b61b34217861b19ba0b642d4864081730b7406181612122015c66d90eb01461aec2a38cdd0b52098a006c045035600e4093905f027e051c0a480d1000e000c0068cc518d6424477981b10186336c02b8cc7047208343a3874b0e161c4485a8cc904be33342c182b904160a5c6658d77085e111c37380b919ad08360a48c6b028e3314061813f00ae08e40288017198e06c40d5811d071243ac666825f19920d2c1618583041a0c741c686bb06de33740c5831b1e3a2d04247859ea1d7011416e86bb19ba115478e80a7044a098a70ac455018600fc16a8814908b337435d90e88c9f06ac01c833d00123a2474d8711001a086a004c0070012211211dc64f01720acc16b82d31992332c81d8cc71d0a385411d508b80b6422c66350e999b6439e2638cd8a1c711ec66b4edb834a069c6618343199d094602d85a919a600f40548099012a025c6ff8c6b018e030c8638cd7198a33342198655056a0a5c1288e951d2f06a466d8e5ba11e33626ffc5a921b133a66ff8ce919a537fe0628c6b019a0f6c66b4ce98132151a375c2b5052e396a092c2d7003a0384092868118421a8411b412581a2007408e81bb09720b5c02186750b4208c411b8239066a33a46658e97024a1bd43688f1d22661bac6ff906d0152191476d8e2b19993a5e6618147029233646628c6b2122030c74b84de99d306ec19f82d703e20ddc14985f119d230840c550e18dda436c19a83431986052409350db9b8e43661ee8cd2873b) (q (ReplayFast.packedGroup 6 0xcec10645ef999e3f5466545eb81ba330c00c809f0bd5168e2d185468bd73c3c0668ccf1d8e0cf466445a3841a0cd406e8cc3003a029411b833b19910836106845319b60374661842f035a111c66b80b301a2008c2268cd500ba1b9409f8099002a0144832420d81ba330c0118015013e0f2c2a384b90b2217bc66b85a318d6003431e80c7198a014c02881a50472089409f820d1991168e2d18ccd0796124425c854701ba330c0688cd9098e336c0d681291c1e0524058859100462d2c2f545ef879643a405985470b220f2c24884b901ba330c01180d1035a10d474d80090bd7332407081248b47037466180d10b460b2c16682c91992333c66583cb0a8e12e42c8905f0b571bcc83145a3813e1bc4863903319ad008606e80208b4304942a34407a0ce33121d1c24718d50b0604f8245049633348638c6a84a3134c7f1423f8032027c05480b3014e112c66b41258b4616ac34040df9dfe395a011c2b30032027c12882c119ba00741d180df046e18d4053802319a60f6466b80c70ac9037e1608cdd0046334c12883a301a2027c19a8315024a16442d0863507aa308406f84931986153466d8e1119aa17cc66583d9047e335a092c3150582337412883a3056600741188407199a0ad415c8ccb199e17c40924407813e101a160c02319a609441d182b3003a184c15d8ccd05823cd4118833f84be1592160c2c7199e0acc04f839b04a20b0466585f5058e333c1d18315024b0d140718680804709441d1802319aa0cfc66e82c7024a333a19fc01d1fb216a42f783150c8504961598019013e008c66a844d014e2dd40118cd5089a09441608ccb0bea0c54384402384a20e8c04580830566034400e83e70bd60cd432d8ccf0686330c0928cdd057633346638f3504620cfc11c8c6b0292008c3e68120824b330c2d48fe30922049232dc31504a20e8c16382bf19ba332c2d485f10c8730847f1463d8032031c37145eb87ce09441d182b3003a08dc7ec8f34880f097c63584070b3d09461d1825119ba0b046658a5d058e0ddc667425184a2112c22a856199ae13261ec8cd284a30e8c1598019003a027c05384c90526332c15a8ccd0ac2094466345618c7a0bd411844c9856600641d1801510da038c32183d58b422d0a1d1ccc9057a332c1618ccf06ee332404f82c3199e0af47b38cca86db0b1466e809f08963b3211fc561057a332210bc0390076421466141f583561b5c01c80b31be6332c36a811d000e1d3c16182b91992333481981f104be0cfc70d412388aa027c16790c6801f33240f58cd320e61c4c38b8e671c1e1d6c007812319b612ec83f41239992334c0f590730e26383c3888441058a04fc01d800d198a02d466b80b319b2056c8478cc31d120cec0fa400f88820b142cd813f0076003466283c70016003c0918cdb016a335c0598e5b0dcd048e09f812320fd084e1678e9e838341d466340b58892031c66c855b08f602dc669803f013e029c0e08cdd0b2a02d46668ec705da33242d88249138d02d605b8cd3038233742ca8441007e1124063809f014e0acc66c855b0bd60034662908f016a0f54668854b083a12e42648cd519860e8c3aa83c6838300fc22480c7013e029c66c855b001a331484780b719a60b6416a8cc91996152c80485991d0a12e426490cf198502de22980b68373027c15982bb218e33320a8c33d216e3ada099ce6720c5027e04f8782816f3bd466c409f82a231ac0998cd7012a027c09f8051005a0b8204fc36d0266335c21a815118d6003466280b30372334c04f8cc9014606ec66782c3067a02dc2c883d11c0e12e466a805d15ad0546099859e816f027c664813319ae02cc16181b919a6193c25c8ebc816702cc05b8150837304cc10941a39da63362099c09f199209240d1813318d6027c6648cc717b207ac66781bf19860cec0e08216834704cc635800d198a027c66481a30e26383c0dc8cc3028e06f419d8cdb024e12e425d8dd519a507062c885991bb6334a099c133015e40520dbc65b08f504ce86c8df70382335404f8cc9049604cc66d81b70e5208fc663472980ba027c66486d71fd63d420e0c1c10c3511b67f9829283833814703841d103e1de481185791f9906de04f8cc90496028c04a80850b6a33740998cdb087e10ec6698cd507c6381c668841d103e11b423c4133813e33240d181c1038606dc6618133199d16d66f18cd8826716d4662409f813e04cc662800d036637d46354133813e051c1b6409f813e04cc666825f037606c466288bd06db06e466141578146025423d4133826602c605a80b102a333140068c6a8267068c09987270e521b5c382815718d600346628cc703a205441b68cd282a3153c0068cc50346028c04a81bb199e06f466d855302a2335c322847a82a300f421f8bcd19b21fcc0a8815b19850db61b680a30a8d1c0e38c8cdc826704cc16e826b013d04ce3818133209202840068cc5198e1c6466e8737199607c46e38cd3007a06ec6678ee7052a0a342f98cd500ba10e48054703813e068c36a87030e46055c635800d04be331466680b503a2153c39a4737856a0a5c73f4735a092027c12f8ccd001a331439a87bd1ea11cd605180950c8a1954871471985761cd20abd049198e008c0ab83dd19a60db62d4874519b904ce0dd813282af011c05983dd19ae3794669413382ae) (ReplayFast.packedGroup 6 0xdbc79b87470dae424a070c737198d032e066859e81731bac66540af819604da048cc6b21b231ac0588ccd059e33741668ccf015e331404880b90197056466c40b98032027c68c81368123330c0588ccd0596332412582cf19ba165c1668ccf0166335c040814902a212e46ea4085819a084a01ccc6b010a02340478091013e00e416786e08123010c8694039998a31ac6668023085e027c01c8cc9012211cc6ff8640812310bc04f854b2152335421c90e719a500e6042808d011e3b82011c2d905b6332484b8cce803304946698019004310fc21c843319b6335466b90c52151006606e8cc30046034400c809f0042336c01c80cb012233742018457014e02e466b8fdb1dbe031c6628ccd18d6051484f40b98196008466d809119ba100c05c803901ba330c01180d101c233140d2865a81c304941718cd28123008466d80cb017200e40928cd301ba330c01180d1002a006404f80e1199a3b7c66b81290472024466281a507b631ac86380c5089e39cc66a813f00ba39d2048c1290122332400683a28253032c0108cdb003203846668edf19ae049466980911992166c05c803901ba330c0118011034a0b8c66240e1824a334c0488cc90b36008466d80cb017200e406e8cc30046006481d8011034a038466240cb80720244664812519a603746618023019604a40ef8cdd0b36193c66782cd05a63334665903b04763a1466b87170eb63fbc1cf8cd51bae3342094c0a500720244664802119b6049466980dd1986034404080b30162335c66685eb059e0b240948cdd19961bd42cd813283bf00e40488cc901ba330c01180d105b60b546678ccb03560cf476840cb80720244664802119b60374661802301a2143c66a805d0196077c66e82db199e06ac76141df8196008466d850f19aa13fc01c80911992049466980dd1986008c2cd864f07e2333c2f182d31995032e05280390042336c06e8cc301a2020405980b119ae33342f582cf059204a466e8ccb0dde1d740ef4039812233240108cdb024a334c04f84b919b200e405980b10172335c66680a50ab617ac16782c90a8a3374665859b20c63b140ef4039824a334c06e8cc319b212e40108cdb003200e40d28cc50196038679c9054819702947f8403981ba330c0488cc9067603746618cd90972008466d802301a2032c01c8cdd0806038482586e48073032c0488cc9024a334c06e8cc30072008c2cd820d1d121c4410d420d8042336c00c809f00ba3354227850f0546029a065c02119b6027c05280cb00ba3354287854c8197032c66680970122332406e8cc30072008c06880151d121b94388813f041a337416a8ccb1cba08e41218e7318d508360928cd30046166c81d821881970244664812519a60374661803900460b3c1648cdd1996166c02d8e6120c502460108cdb01220b4466582d919ba016c01182cb199a02c406e8cc300720b5c66781ab0dd21d7c0ef80a501a2027c0658cc50cb612e42a641df824a334c27f850f0f6e3352065c09105a2332c02d80230596333405880dd198600e416b8ccf03561ba43af82d919ba02940108cdb024a334c0ef84b919b215740658dfb19aa13fc3db41df801a31ac04882cb199a02c406e8cc305ae333c0d582d11996016c04b802119b60494669802301a239d409f8cd903be0f6c0bb8ddf19ad0246106809081c3115c7f840cb889e3e3a048c02119b602e406e8cc30046034400c801d013e335c79c8449198a029c0d280c718d6051406584b919b2156c2a2850f19aa017477f80908197008466d812519a60374661802301a239d402e83d719aa33442878dd68173006404f80a90166029c2248cd680430494669801d0726332401082d701720cd411780cb01620cfc66640cb804202e419a801d0726332416b82371d46332c02d859101ba330c0d6812519a612ec01c802301a2006473a86e907b21d6c66b87b319aa051c0658cc481730e4c664802105ae037466181ad024a334c25d80e301c2008c068801d1aea1bdc3ad80b91d36016c02e800b199633541e383770b22297411b85f5068a1a0205cc12519a608fc2d14021872633240928cd30032027c6678021017202a405980b119ae333410982cb0b4733742ca85a28173333c0928cd301a2037466180211aea39dc1c98cc9035a12ec01c80231d3637cc66582d1080602e21c9c5f10be633340928cd3072633742cd85ab01ba330c0d684bb004603442d180091d3516ae0928cd301ba330c06882c9059a332c667833d0b5635d21c9c5f3199a037466181ad024a334c25d802301a2027c167823f080639d474d8643027e0cd419e8cc5199e03241c9817503b9100e00e805b00ba332c2018cd48c8717cc66682cf047e037466181ad024a334c25d802301a2196a2f9c0dd198606b40928cd30976008c06880b10c8631ac0068cc50dce33742f9865b828e39d22f9c01d00b601746658cd50cb617cc75946e78162037466181ad024a334c25d80230b3640ec008465b824a334c06e8cc301a20dbc1bb8ccf067a35d47718f368c8702c4321440388a217cc14981810805190e06e8cc3004606b477040118eb200441e3421b843618f60f58cc68b47049466980dd1986034400c809f015202cc0538cd70892111466d8e1119a9083626481258b46083466480e101c604922f8c0dd0676330a106c0dd1986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16448458cd9099a3d6c66181ad19b5008e66c8085198610bc0408cd3008a00340048c6b013e378c66e809119b610d421d8cd719aa39ec70380230c663b9466240918102437466940858102334c00c809f02a202046698019013e374468e813c80231664008403b810a00ec66b4085810a0b4466582d919ba0034058800918d6096c3268cc704ea17742f18cd50fca186a042c0850113020466940858076335c021809f0dc50206004856480770024819400d801a3332007ce1b055d00360048c6b013e00340078cc90086049401d8cd30b2a3374042859e807700242ed8c6a801f003404f85970b32337466982cf13d50036006800918d6011486c400d801231ac12e800d19ba002404f803b010233242d8800f1d96029c6658091059a016c7428ccf0e22336486e8de31fd6336a040c00918d6020486c4083827e04d2040c00918d60b2c04f86f10b3d00f6729823080770024635800f0a8e4362007c00918d60f742ed8cd2801b0024635809f010a0b3c66b80a708aa0daa004c00d19a60024007808119ad003e264800d801a003c78e8cdc801b003c66e8123199a16442d48cc9056e091400687270e2218f410a400d801e33740918ccd0b52332412282b7001a031c66b8655011100360078cdd0246333422a800d198a00fc04f80a705660b6416a82db1992332c667824503de00ec2c882150e221c9c8658cc680770034662800f19ba0b6c66781a705aa332c02d8123199a0b64664824500760acc0588ddb19ae19543de87270e461c443a78e5d086a0cf466d82511985003e004800f0b221654669859719923f3c2a3400f807a335c0078cd3001202066f09042807b1324007c009001e02642238cd71fca0b82007c00f1c2a003c04f80c51d8e4024664400f813e003c664803d199a0314763403d8012003c6649059001a33140408cdb007a333c0d380b319ae10dc04140b38012031c02b813f0169020e32682dd0c26002466b865f1032205c543403d8c9a0b743098009001a331416b86dd045e335c32f8edb042e10dc01e40818c9a0b743098009001a331401f809f088606a435d8ccf05ae029c11780c7042e335c32f803d90322a1a007c00f19b64014221800d198a027c0f48ccd059a431a007c1b9001a331404f800f011a069c6678ff5068d003e0dc800f199a193404487270e220702007c1b9007e027c0628ecb218e332c1668ccf066e3a1438987490e1e1d7406280090032027c1c6836f031613fc2878cd5087a0e843dd4009807e027c0048ccd018a00f40598cd7010a337400784470de20b34176847b199e1aec8628cda801f08e40048ccd198e097c664809f007e00f40598cd7010a33742cb90750e261d240408083001a006400790c7059a333c19b838d06de06840c1400f99a608e40048ccd198e097c664809f007e00f40598cd7010a33742cb90750e2e1d6c00c84450892335466d8fef0f6612e4661800f026d00f60048ccd04be332401f803d06da0b1466b8cdd0246132201ec09f0012333401f803d19ba02140918560807b027c0048ccd007a431c217825f199200ec6638239001a33142cb90750e22063474b8e88831b33242cb861300ba217466a844d0b6100f60048ccd04be332411c800d198a0acc16782cd059233746678ccb0b2e069c2da903e8013063466e864d007e002466b80c7013e00f422380a7056602c416e8239198e068c6648d77044a332c15481df00b60a5c13a881b1d2a187c50341a38c9a0acc058800d198a165c0f582151c2e1c4414b872719961ef41698cce831b00fc0048cd7018e027c01e8447014e0b7416c8262807b002466b80c7016208e40068cc5007e006404f8cd3034600f40e68cdd0896029c16c82d505b633246658ccf00b607bc74281a720f61c4c21c843f0e0a335466d81cf031a42820e6c03d19a6002466b8239001a331432682bb2086376409f80b519b606a40448e7d041900f60048cd719a6068c2a7803d027e376482141a3818e00fc04f85990b2a332466e82d91d3d00f666981a31986002466b80c7047200fc04f81cd007a016c02e885d1996335422280a71aee0b542d841cd887e02d466d403d801a33140e68ccf057200f406380b120161c8c04487190c8a2f7c66e41cd807a031c058800d198a00fc04f903d1dde337432682bb0882022439287230eba1d3c0d48cdb1bba112485484ff1faa33543db8cca834707340d18cce839b002466b82dd04c6027c01f80c7207a08e40068cc505ae1b740538cdb089633a466e40098472003466280091992073466181a5028e132432a80b1001a331410c81d10e0e1b4471587bd05ce332c667829503e23ed210cc00d198a154c05b8cda839b407c0e684c884272a1c66e40098032027c0048cc307b2334c83b8cd8811302c417240098992003466281a5056e00ec32a80b10472002466c8e99086210d4685400980ba335402d8ccb0112003466281a5056e02c47028e0709721644004864f066a3a8c667420d816207420efc00d1d2e33120e6c019013e054668e8136826706a466241299f8a3362092c09f01963b1a070cccb199a04a46678125199a053c76d80b10032027c0c1818d039a1c1c36880e082530ad402d814f1db60cd4058834319861b34849842f066a027c36a86d90dda1c1409381d10972153c297854b19b504960a783350162) (ReplayFast.packedGroup 6 0x299a0d2c6871f4d068e0c18189037a144a0c6c017003a044a0c5c01d142624c41df415180660efa0a2c8b1028a03a407688d4828b24140738a9a826700c41df41298186413a093c5e7202e0dc2092c0d70309048e35082271ca22ec40978bcb0cfe19f426c84db00ca114c0e180a718560b340258260824314b442140e1976a184451f40df9f222a92067c5fd055e114483540cb8492323a05cd0bd0172173c2e18c4a817342f46298581217a297a05bc57d002102d60af87be81670a0c15740b1821238f2057c4890ec102a6096831122c9027e3158d54812718bc784409194ce0cc2047c3b30969023604680e901d62512046c97f01ce2a7a045c08912ea039c54a408981d203ac49d4087810e347c0a48c8c810f053c0a38c80810b19dc33f834e8107278c1f08cb88103146430183e90f3a3c4202ec0cd1be1016e63f892e808f12247a3403ba0ba37aa01cc4e51f0900de1c386111081008e138830707160dfc1b84021850617f200cc01f0afa0a24008c3f70bf900364bc85250a422faa005c4250856030403d40098cfa19d41a6400791b60e2c47040058c72190422885fc80070fd479a40018016330c0018cb7001a33240038001000a006466385830022332a001c00918d60084666800321b100860068cc9000200140108ccb0b06331a010c021199e00346648007000a0064008c1f10021008600280cd19ae41240058cc3001231ac0038cc5028a0004047808b01523bfc02386d503ea3cba008cfe919163ed2006c0070002006416182bd199e332c0d08fe8800f001481a8fda8007000415c8ccf056a332c15d8cdd056e3324045800b198600140548099001231ac2d483d1029212e484990e10da900060058cc3000a02a40048c6b0002023401b8003001a3f6a001c0010012008c00280cf000e3354662802119a6002c6618c6b0022332400186d50dda1c347028e070972164486487b0800f002c6618009087a10ec0034003998a0044664800b198600246358145004600140678ccd0002008466980a9008e000c6f28dd50b2212e45a58e0f0f610046663800b1986002463581450046333400280a91cb202e436d86d10046333400880010042334c00280a91b8e1c0a01bce1500470004046800b19860014054800918d6033466b800d801a434a008c001011a002c66180050152026404b800918d60cd40088cc900460324662814505821c52011c001066a00446648023086a336c22d802119a600140498009019e439c43f40238016330c002800918d6335c7ed80cd198a1eac6664011866a0084669808d0016330c00280a9001231ac663800d19ae3f6c0668cc5199a05141278e591d02038436a86d10dda049c25c801113ee3372008c005001a335c0668ccd1fb633140108cd30c9a110c3de8cdb073a333a006c02119a610d421b8cdb19ba16a4094400799ba00e466d4001801231ac858800b19860024635814900220034000800501520024635803701bd00060058cc3000a02a404b800918d6027c02d80870002001c665804706ee1b543768ef702410046002800b198606946628fdb035a336c17180b719a50036008800d199900460048c6b205e00246358eff0016330c66781ab001231ac01b800501521b3c6638ccf001231ac0058cc30292002463580070016330c0d5800501520ce40908e6b1cb100360028009019631aa005c0050016033466b8023001231ac66c84cd06d5002e011800d199a002c6648023097200448128cda80230adc0048c6b0486001421f80110352101a008c00501520042005c089013e006400581350682008c002809909a21682005c023001a04fc666800501520024635800b0daa424a005c023025e04fc66684b9001231ac01d8cdb00160aec15a8cdd21b6332a005c00918d6333400280a9001616446df80b9198d002e21f8751000a02a40048c6b006e0f1c1ed800b1fb604cc3a7403b800a002400c90671e4d008e0048c6b21b2001404c83ca800b006404f808119a6001401d845319b606a40d68cc51986008c057403b8046020484d4023800a02046698023198606b487440238102003668e8cd2800b008c665808119a6011404f80051faa029c1e58ccf05aa2112002c00918d600dc00680b10076332415b808119a6113466a824308a6336c7f68723000a335c22a8ebb19b9008e0028cd700460204669800d0076332415b800918d6090c058803700b640fc2c88f1d04250016011808119a60114006803b19920adc0048c6b048602c404f8447000a029c16a8ccb00ba020c81f405d800a02046698045088e027c05382db012100160408cd3088e3c140428cd519ba02046698447013e011400280911faa332c2f1803b199207bc011800d056e0024635824300323a1438787171d1a1d743a682770c520dbc3228479080a0fbc27f818a800b021466a805d0102334c2238023008a003401d8cc9056e002463582430162027c059903f000a17ba059c08119a6020e2238f04800b008c006803b19920adc0048c6b048602c401b8019013e1f043958005066a0cf472b8083198502466678447013e06ac0d781a71986336c66284d3041502160408cd31c0e164466e8085199e02046698e0500460034058803b19920adc25c864f1a32330a042c08119a6111c0118045001a00ec66480b1013e3f546658dd51c0e)) (q (ReplayFast.packedGroup 6 0x1ec615582af0f5702fc17e479d84ce098c0168f0a815f19ec05746d984c6431c133403f807e1b623c1c03f21bd1d7e01f881486a700fc1a946d1807e1b422f7c03f0bdd195601f86548b2f00fc2cb4583807e160a21ac03f086910c601f843085c700fc1714165807e059220bc03f082d024601f8090831700fc0c5475b807e42ba3acc03f16c1048e01f81228eab00fc6d64093807e024a3a8c03f1cf51d3e01f88c28e9b00fc4c0474b807e3e7a3a4c03f18551d1e01f8f4e8e8b00fc7b14741807e44fa353c03f0d4d1ce601f8d8489ab00fc26a4737807e365a39ac03f17f91cae01f8bf28e5300fc4814727807e280a392c03f14d91c8e01f8a6683cf00fc0f34719807e26e238bc03f10d91c5601f89308e2700fc7654711807e3b22053c03f014d1c3e01f8dc08e1b328c1a746978ade211a284c69707ce142200cc3b300311b9e01f817f07ee11f423886e701260a1c2fd470980d610a2010c2831052008200fc03f003d006601f83bd030200622d2c03f0b491c1e2728f9a8e0b00fc7bc47039852068237bc03f02122c22179c03f00f20abc7d482eb05e61a2c40a846b17660fd422783f30dee216c71e80d28def007413f8c288193032416482fc8deb0f5c6b345eb8bd6348469146f389020a92378c3d71a851bb6240839284af13fc1fd40cb84ae357a021c147190900fe021803f04ce032c4084699910e19ec7bd44bb8976349a15dc69905751bae37585c70ba63132375c9d90b7a276a374c67d0cf219fc2d989130b590b562fb85fd05aa39e2373c46b08e2029a331ce051ef91956331913e8c97192c32a8d868dc7172c59e45f1926a17c455744cf8dc6173c26785d913ad1b8e85f8e8f13b91b8635d8d948dbb2ddc5c0852b16d51b6e6d783d91b690a8e151856886a7421c1a946d99b8212d236bc38b163512ee6cc84bb1b211b5656f8b6d06be26fa368c6810926007a367cae517160d7c4e246cd9346180c4b8465b836a078a2a6c54d042d190e363895f0c9a256c5f789590cb6258c362896708ca190c3c8465b8cb61b144b3465b8d8e257c326895b17de2564327c2b50fb61742326c69f1411190e1d283ad212a2582320cb970c7b23d41b38a828c5330e42988c108c3f05240a18c708c3733b40a68c768beb0a0c15645f3a29a310a2f8c535154917be2be84348bdb034c7ac45eb867635222a9c5531bf9179e0298097045d178e24784d88bbb023445a80ed11ad176e6db864d1b0516de066847a8b6b19e433e85ae8b5710a484684248b4f169c5e186111499169e307860d143d168e57b8a4d0c0a31422d0c7850aa9167e61f8f468b3712142958e6c8b331a3c29686c081c706240c3914f01c6028c2a384de86e71cf43bd83730ce237122cbc435007116466f08e248b0726e400f857d20ad15962a38b28815b2fec3018ba480cf02b403345619bae17da2aec5ff0c062a422adc26d1ec915662e789c48aa73fe4843454d8c6e3cd2218c9b90861102e205894c8233388408c44318d4a3994461440b87162522045c08b120203b44684067881610c403345458912379a073c5451eea03a40738aa08a8b242c45b80ed11b1063e75687870d0e0ea422f81a50ab2063c82045378a3a24f2297c6870d1229d2287c6870d1226ba281c8810a4a25f226dcba30bfe2e92269c93711560d9c4b444d193962a0c1b188f48993025c032881c8937310444a8c4488f317fc5c344419e5214e42204473971218045c944539b622d3a221c2d116fd11062478f3109ad10fe53e88ef06c6271221ecab1171510ee33e86790cfe3fcc52e8eb30b5d10e68598d7b0ad110de242853509790206295845f010110d607a8105003d06561c281948867145c7de42098d22082220cc5ff1df1101e28c8f10880713a478041418b0205020dbc0cd036d04a601f812887e30a5444143ef82a6382a1eec1531c310f562288d70878f010c6bb43a389123cf21d0c0c11f110e7e30785ec873b1adc24d43938d0e40a21c6ce4d121d0de62ff899486db1494810436b8d12289a1a3c5170a6d0d161898b028683173c400433f9c0a3754214433d95a22de2176c03108420ef2173c50f1c050b9633b90cc8107278c0418da085c7042c07c90ae85c30b5c11a42d191e607244b242cf820e00e2162c5550832140a161c48b0b6d0b0629889fa857b1f0c39d8e3282cb0de40b2886c857714c41c58e92857311fc88a8084856b14744cd42b38d3a1ab2116c22d03f50a963439006852f392478384b084ef04040b6427589da38da12ec51b1671096e0dd818684a31a8c4ff4083810636a2127c1d11b7e0dea125c0ed1a110656076852503290916541824395d60d6c5cb423f847e316430e8c5a847f185c30c8c56836f112c0db423b870e018c2938dcb0549086e2bc857b052508668448f4d1dae20b2089c3f71eaa124c0898033005e411a10bc5fd0bee0b54320421580663eba109c48b2046138429c8f291e7a035c7ee87e509ae15a47378f310b260c445378e06841b03240f2420b89b603541aa41f58d3a28220f7c28903f5045e01984ad1c42045a0f5c30506fa0caa0f4c5211435077e1a7835105ae00f20e8c2d7046d073e1c589f8839b123c7bd41c18e8228d20dcc51d075a460a0d7c2270b4e0f54729831a835b0eb41d58ba48357147c45341a98a2a14ac3e34045808a) (ReplayFast.packedGroup 6 0x265a4abca7f070a258a49ec16d01aa05aa414c27f1051206e40d8960925b112c31f48318bd220c2495c07313dd22f65bd851d16ad20fe33d883f0e89207640e88bd176d246e08d832e91ab275454b852315151de63bc8af10a462be2414c22120f11de628f851d15dd1bde2d887790ded0426196833302121c8a37bc5130cee20a2207c6f7065d0fc620783f113bd0dce4ab837317c51cae496892b13a5107e39585890cfa246a011c0231836107a011c5cf00462352423cfa9056201cc2ef481985e235fc416441f8b86008c53f80230b86021420f468394160e0c5414023a112008a21dc333065a0c3407d40238b9e2064844843b004507e66cf8cae8047422436486830b9e021442380ef03f2173c04284cb1c7225645028b8716f62d9458a8ea5120e008a42dcd150fa91a0e364893b0d06173c49e468383f2041c01c808503f2173c3418e350996216a4adc3a521290a9629282a483f342240fc492d8a4a1474496436186c223ba4acc08515c925365358a7c83f3173c2ea8b8903f210ee49d85cf010a1aa43678e0d105a10ec196494587522f0249ec085108f2b941b0884683f324ec70685d50b9e2e242e7893d140a07e42e78b870b9e1b2458a902716f524f604285cf15c924ee2e7826f810a09ba49cc75b0b5d24d631883c90b6124c637f81a0925f026417d48d985de0134135455da006236226dc55d150102b626d86090159244e2b98b688183030415649018a6e24e42908a9691af240446b490f8cfa077a47ec8fd18aa180c5e3490589221ce2481c60b0c122862480c5ff0c16293a47ec5ff0c122f12461c8c31772148c5f2436786ce2fa428f8ba486cf14744f9408586ce021484485d50b862e3a470c5291c8117662c389990cea19f433d81df01aa04dc05081bf0bb1236611882cb0555235e62a860514a123262b983b7114d22fe7e88bde810b1b24042483f81f212d232dc57517ad17662bb823100110cc6096839106950c2678f834a810b0d9c04285d90fd20c242c7833101f62e722ecc5d91192196a39cc6a5107d196e2e187a48bb323241b3865b010a1aa40098ffd0e721a0c2e18b6712c629fc5be8b490a6214841c2845f0bb21f1a32dc36711920214354801306ce196c39cc3090e71196e1b385c310fa258c5ac8a7f16fa2d241c2818f0bb3180c7a68b8c86d306ec74143538cfa235a0e1c58f0b1205161db8744810b0d4c0e18ca306ce306c1b385891a360da42c781c30f3a088c46483530e2a1aa4009865b0b3e04548c981810a8602142e1814486d3070c46485d906d22ef22ecc5d90b8622fa46bc67511b10d4e32d88c90d520d9c00988d70fd202741a98131003d0d4e04e835291af0d9c46b81310e29235e35285530b0e0ed438c88d88cb7070c3548367129e13f232aca8916f9070e1b388d7076a19543f4801f02561aa40e1844f09e6004c2c48d1b11c2013406b865b02cd2386135816b05ea196a32ac36711ae0ed438c88c90b121c5433d86750ca923661a8834f0fd22f8232ac12b03bd113e1d889990b0e15dc21a41c386ce070c272804683870d9c464812f0d52004c0e185530b0e0ed422783538fd223f41a9444f8e3223641b341c386ce232435286a90026235c1da871911c21fa457d801f04463e0424888fd16161f440e1846b089e115c55d85750ca9113e32f82f5082e0bc422785aa91fb381c6f2882b05ea0bc42d548e186ce235c1da8719119223663f48c2e91af163c1b3446b88e211ac05348c9a1120d9a457c0990146078a3d2c7a511e1018e45788fd00c6232246ac5c31709234628a851d17b5230e28e851f17410a961c280ed05491b9617890a6890f121c37244bd909a16aa1b3c5c30b9e12f45c2408586ce344a01ec085007920c64188c1e917b148c5f14367921a0d9c2f8484d812a213245bc031034122d6245868091631a3400f48a78e1e1d22441ccc10fa9220613f82aa821f0e3c1c880a681f7043c07d487f8e1a21b63878435076612da422c57b108921760de854a908b19ec386c43509611566188870c826710940998428897b12f42ac468d9e6612c22acc5d90ab112f625e87550d1a2112423c5cf11dd1d5611387550096099a346c2270d46211a25ec68d0d92089c35184bd108e21162e78ab0897b173c34688450712089c3518721097a1f643418b7b16ca2d5c2988ea5015e1f6c3c5834503562d1c3dd8fa310b72dec5b28b8712c2281475289ed1f25211e1848e0d069a0d440df8eb104c512f62e784bc908b089c351834d13fe0d2c2da8455025a18cc0538417009a09a225ec227097914de2928536897b2dec25e8b6484ef076413b484381ae0622346c5cf103112f624085310d4612f433e800906a20e2408e86aa897b1a3435180270b5e0f0430984bd1c2631ba11dc611047503ee07d801e9083146c56048298cf616ba390c3150e41207e1e08fb8903b147c28e8b9e88c71824231481b870a29f240cc5d51711205e38c868086e7255c292899081370e041c5809b0a5a0dcc3ea481589c2067a408c52d1ad520067cc82128f7f386c67747bd8f7a01e43df47f38c6a18dc053444d8c6a41bc2268f348eb312243ac47cd85d20bbc05347c1812e37ba0eec099014607723dfcf9b0962123438147bd9f3612c425b848d077a00c438147bb86ea007a3dbc2671e16098a3d9d0a504c1))) (q (q (ReplayFast.packedGroup 6 0x158c043805d0816044c031891e8227173c493408789f213340fc40838666001c36480d704fa060a031c5d50b9e247202ec4cb0b9e3012021cd27029232b2003c11300460174196867906162a544c4843b13aa00cc23a80430d5a0e5414580070539010e02e833308763c34017832d06162a544c4811313aa11d441f8033061a078427a80630c72020c02184c7010d020e27a8475072a133475c80a1046e292c23a81e107a5018e196830b061a276c14982ae80bb383421d811300ba0ccc03183950046020c362828b000e0632145c39503c23014656814f1a75020e1ca802303c20a2c02d8007031a37e419680330d76020c0ab891a831b003446588e311be249463288c480bb0ccc21d805d00c700ac786405d8876044c50384fd18360a2c0c6829109ea1a7419680331e1a19fc0178063085a017426f8a6d04d5017602e826a80c7281c27a839503c211d402184c706aa001c47d8d5119ce35cc6c5806305360e5a1aac395081611d40218267010e16a450e428b9d7209f647c826a835b0294497411385160cb4199867f0cf20c3c1858a95131210ec7868033107e00bc15782b104fa0bbc0d683db03c2016c00383950cf219fc20686bb06aa010c2a4811308e91aee1e78ff91b011036545829c87b73ae40ab88fe853b0f6c65641ad83c213d414e81ad081a1aec6f88de509bd1aee2138e0700851036545842c835b13d423a8043098e11d402182671b8e021e23a8395010e001c47d8d8b07c632aa043c395010e06b4205c40b029e051c63b440b9a2e052464141ad8996172c0d6840d0d7632d214eceb902ae10b414e43d3872a0f4c37a84cb08160cdc4ee8c871a7a0eac4cb429d9d72055c27a84cd05392a565078ef1018a0ac2503c6c509f923762e5846e80870e541e98043000d20ce67185791d9e18ac4194361923e0d8446e49cf91d614b4476490d980e17da47cc0a1012a0bea145c1e106660cb470680d90cfe19e433e830d072a10ec786803300560a2c16a86c509fa23e46d98e0500b6001c6c68cad07ae364247cc6c51e1a00ac50389cf04d632c4671428b887600cc78a83331e1a00ac706839503c20a2c6d984f500b6001c6c68d3b1a4e1bac2a4811311f115262a1890d1b310a2e21d803306663c340158e0d065a0c3433e86790cfe036454a8097012a026414581350a92044c23a8e0d072a078454b800704ce17e47ec83d2952f099c2fc8fd9008515262a485f909be3f641334a95952e2a840528a949543029c65f826a952f028454ac2fb04d5292e00383d2943b2c5c2de84ca942f287430586090c0e285a50eca1d149618445e04a1d8c1a183c50e4a0f80a200ac1994945928a2fc21cbc3ab075a283a021c3970085273e27e8ff90a8e260e4e784d8853b07e44c18756808b0a740224983895a260a1edcd9507c236321e9c3db07a60f5c1f08d8e87b7362c65383db1b112a462bc8c27003d0fee1fd821694df0f841ed8d7c94cf15e455449cf81463ae248ac461139d0a3e14781fa91ff29bc1ef83e319791efe3158ecf0f7e338a11dc20104750f4e65483d3195523ee47f891508c223ea493c9270b96247a021cc870086051c84c8c7a84831bd41208a67194211dc1e98c9e91ff117c23288fe9517055c0db87511e69001600285f8932f265c5794a878b4a17e2537cda307ca32ca065c0cb0482091c65240cb81963272535ca6b06760cdc6934a6b9a4a358237ac6f514d509761c0825c94db111c2db4a6b9936325c1e98c9894cf091c37ac6f507c20f6c6b246f58dea35a2532cc9f07a632821cbc14914ca0e5a021c043072d29961f083d71a5d297e74e83329233170448c497988be2f3a41fcfa1006700cc19947e5876e042c7cb4539876220fa151d0011f4a0a8a109d023102a3ca429c82130fca25e2509c10114251d263ad874888db3ea442482c908d9294628e8ae294231e2c50849099212148c28e8bba8a131424851491b9e56246a400c8011029289e0eb8c8a833f13940cf4a1b80261b2a4c8cc1f0a36264250cc101143210d2436c3b11e8e3ddc4364a19862e09fc4a0812491030bc44404a1383b20684039868b09da0ef425b4a118a6206aa503c4fd06a903267d480c91091280e6b182ae93ff06cc09a49f793323e0c4f9c10b01f21d12411c823135a08044ef49099746147c5f345dd8c0a17fc505408d8bba023448449ef88ca2eda4f6c2cb046d20e6387827f20f11bae41c8b7a89ab029426a464b8cfe192a2a9c5730aa509de276827686830d04375454589c2151221bc691086d0b1628a82c4819f033c2fc40378a4e00da090c5150241062e00b818a93d7343453249e38a3228420c8c689032127760e48ae2806700cc78649db844a0ba413049d780e23d8247cc3ad07562bbc47c811f17312756199832d061a2754786807713a70ac44e982ae93ab21247d489d385d20a4a4dcc225135f0ba413149a39d6616c24cdc3ad075623e24cbc3ad15dd265603a803493272e044c5c51d16b9260628a85211315192e18680fb011e1c8a2edc64b0bb51cfe39f8a7e92ff184c55b4509874a14224bed197150525ee58a837d14f925e60cc856892eb0f04696425d890a14d412e4971a2062fea09dc13b037e05aa4b2c723065920a6414870e92bf257c28e85251325257e5f2852112f525664ac897f0a422fa24acc51d0a4a) (ReplayFast.packedGroup 6 0x1a144f885bb180202fc07781ef0e1e012c1358aa505ba19642fb85f907ce09b46e982a1157102fe00389f100fe105c387804b04ce089c2dd88370f0e38e4019c5bd006501fe0808e39000e38dc25a8a9d13e216ec60087970d0a40b40e28149034222dc03f80bf04d51616042858502023e6c27787978b7a2aa4620458582023e6c2778e3902f23e5c1d28007010a2654542866f06420c142c28b27163e28443cb499582023e6c2778e390916001c4f88a8514de20dc1cf87870ada2aa4019cbc9006606aa492c08503762832431c1bb0afe1604245817902ee0b543a48a590b72294a316c4170e1d15fe080804b0766265220bc21f20f22ea449282e4837713bc54e887f0cf619fc10f907903762ea47b381ef02810b560808f9707661c640bb801f043e38e43dd848b1f360b5433a857f082e391c0fd834b19d6218a20bc1011f2e0ecc38c8f9b02ee3d640b9801f07e6087c20b81fb04c2397c0ad834a8aff221c7bd862d0c5e05cc42680a685ab04047cb83b309163e6c16a86810afe087c1a683512326056c44b4a6f8a3e2d3a527c2270f4d290e5278a430ba228c249dc6a3044e24e244dc89b14dd0c4e189893a955f2d6c28e8b7e82bf3eac7cb815f04cd29861a284348f771a8c11380af0ec21c842bd87ba90471604411493194c22a0213bc1d9020224c413b4aa98202089c133814907a52a96133826b04462a8617d8ded1ed92a5e140873489ab13547b449af844e1eda480c4310145030e0618168905309fc4e447d1844e20a41334565844626ba051c3990fa2028c2b2470380e61c0a395c72b06ca2402263c131098e44ca0c9c1930d950bce03c810105e6249a414c2270d461c840258a9710521d2254bc1010f7a056c38c87a6837704b40dd834a944f040451343498b02181c23941878e1e1c344348349086a058c4578ff103623dec0c34869803e0c5409588688f7f148c5aa43e5803a0c4c10f8c6686831efc1a042d582f20fdc24583e505a92a5601683be95170efc0a88ab294cb29943454a6f96a614545aa4a5f94be0142536c10b1565299606b8c2494bf031c7274a4b8bf20a2400f40fd81fa2aca10bc3f7110e05cc3f9821685431a14307820505411a9e14190a7016601dc353874d85161d320b2cc371e9219640b24a1d80ee0efa00cc0190dcd11f600c847c941f01dc158493b843e2bea2e7c91f0b9e1aa449d80071e361b3a49dc91f1275229e29a88a686b729dc1ad8ade8f7f15e43df49f3838e39a211dc2df047527be182839e92df001c52f421389c2084a2ecc3b10bb1063e291818e835f001c0d747ed8fda2d3a160c691058110e606b84388e9b02fc3a648a7890a278a048c0f701211b364b786cc845b15cc2c6905b114e08b231ec5d50c7927b633a87210e8908a6114855c916f03f445b49dd80e6274a4edc6131a8127564e3836514fd21c67d58f97086a13ea0f7c21f03dd15864388a828a770fec0ee853b0ad2112c2b048ad8c3a110a045ceb10555022625290a30112022c456490f8cf6243a4d1c58d0aba0022464c3cf0802116245acc6d11691c0e00a810b0e0508b611688c8933705b47f38162914f09fc453422d862608b239cc4891f0a1a3439c81108293057c0a4499784d6177c016858e932304bc0b48f43005a41c21a9c3530b11262652e8c75069926064f9909c92df17fc304896e819f0a0c06749419f2a00c405941b3837a029a09ec16d02d206cc09e40c39fca030c0b347b197ee0f145ea4229a00608a43d8492f9e623abc08d49279dda0682492c12d1ecd248678d86a9123e001c2e786ce923f3d34011491b937a0d7c56e409b930e2c9c04d8afe91ff0a0406748f98e8a1b42471c2df1a9d237e05183fc8967139425948c5972a181450645118a222cd2451c3f5014d20fe3048607168d1cde0038f4b04651c8e38788888a93152450f860914b11bfe4c08990870325a41c08b1c8de311940d4447788ee29bc53241e783ce10a2360c8a30c02443a35dc9a70a42311a358c46113dd19e63428e088c3f097c14c461b8b7a31022d4c5851fc215b462b4567850201f22a4c6110c162f3a27cc0972149054e1a8815304cd096e12d834a89af024c2fc44c78fa23e32003cf1b000d10ce5b98b5911e210cc4b144bd9626147458744998932182c3078b888933282c3038a0480bb0174506443b9c0e3fe47ac404991ee01244b443e1990e34f41f086f0881b105c32f428d81420a344a043e582ee16921f1ca5d13450f6e2bc85f91b9a16ba1ebc37b12820e6a1e9c4b11f0a19dc57a4293852628321cbc46b0b550e1e1c38c71029e33d21c3c14d0296320a1b0c3610296051c676436199ea050c68b43559dfa12f20fbc1f708550c361f183e51b150a762de89208537187c30d429386fe2c72003c109000d0a2e05286b084fb1bfc5ee41f9a296455a0c6c7c9034a21dc3ca849882931bfc0b081a08227033417d41038faa1b0203ec07d0555020e41887c680c709ac4f68266800f0cb418680070666040c39b405d870e25a2024c1c9170500ce6208531182d001e1968007141e012439140079c1a0e54003843b00c60cb4199883f0cfe3c3401986c7005e322402e8043053a363465683d706c236444cd80831ba9021e602823f1b35020e2af84d70855018e21d80070106159c00386c7006620fc4c48007072a)) (q (ReplayFast.packedGroup 6 0x328c6f8834f08fa391a150c5790ec101fe03f86c9054109e61ba872880ff021413c807e86271c941d9810b096d09e60428b830d0a09e409182a104c22e5430087b90f261dac042800704c22e543008a8503722d7a13cc279044e1b2c49a831307fe0e3c1c886d8862709e43658025010a001c5c1831304c212247d68b95150a15bc58e89ef14190c4e1138489000e147c290893309a60b961ba87b684f30a8413c8261010a001c0128b950c02048c34287b90f261dac54282e5122e06e44854279804a13ec35183e5044e0f4c13c828f003d0b965af86fb16d9048e0918b5e85430214580428f862a03545274279802a1a3433f8c66804b00943648085004a1b1c580426984d2279c1bf8a7084d30e0c1be89f883ab1204152417b97a611941604025810a001c01281d50d8a27c4178817b00fd096e4418208804b16f404281d5004a1b143aa8b90824714745c14025804a0eb412d4025810a0754362812305e205ec30d8085004a0754362812312da0bc40bd8b9104d206ec5b64269974e064c006417b8d46089c13487210096013449d86310c66029c096833102a7464c1a54123804a075412d86c50c8a001c042817b04c2186c003851d02a6147400381230c1e06ec0e041238a3a048a0a9ca530c1e054a130c6a3044e1f620bdc5810b46048c006851d01de2b0c6068a45188a2cc4102817a82471a1409187cb15860ad4556425b804a0754362808516bd07ee4eb847a83df231c37941db8d3e076a0eac5cb0d96061c23741bb8d1e0f142988e2c831303445b541878d3e089c56581d482f70c14348839c82d32d742dc8b5882bf172c5ae41538d0a2b3c0c641498b623a0c12841238d0a0694194818c820b117c3c840d1890214c4725408f86ce16e4461403f8b9625f2019c9230171009601286c90291009601280d1006603d4082803f05e21c640478007003e087c49782610cea0fbc0fd834b04f2464a068cbef0d9502fe6dd8979188d023e440801e806700940198fad0d8a021403fc5bd172100ce01280330d9613bc25b84b110fe0ecc10f8839082d00ce012803f0b0211d40918313006618e405f84ef1f36150c25b83bd1192012c018816902da0ac43e083c28067160436584ef1f362a3c33d84b707f60ef4457804b02d90096019803f000e021403f8ffd02921b140af8543004a039404780d101a610d410f831102f619d40a9417b862210d410f81fb04ce0cc4142804d072d034646081ed0d0a16042d187b90e5e30045918a85065607ac3358b371125023e01285ef011e10d418881ee811f00940af803f1085009604281490d8a00fc03f8ffd02be3004460800703da1a142c080250b461f0c6e1849b03da1a1446085810b461f2c3c587c90f2a30045ca8b2322ea3f82012c14900660094188808f01a219ec0f7870e81a300cc0a48025011e0c4404286c5007e01fc7fe815f180223042a1800701a215ac33a85a502560d3c1c482a102f6340c191839f141905ee3428205030d034618881ef003e05ec068804d05ea09aa0c3ca45146a28fc52983210b35023e1d9808f0cee19ec05480d100d711c4035842c81a3135c0498287114617da012c15f02921b140198085007e001c0dd8b230c5a06ec362807f1ffa30042a18405092e04fc2588189043e088c00f81871a060344745816119c2009469a4189831204ac12d41bb80960ecc04780170cf624341fa803500d606ec6e685f90cb209aa0ddcba905ca225c78c415f8066052401f807f1ffa06ec082871908020f6407a8105003e087c497867502be12b44f580a1051d100624585ef05a906ee24581490d8a00cc042803f00fe3ff400381ed0d0a16047cb83a5037619d416a85a304221f243ca8b230b510f6600381810bda007c426821f06623bf417385aa85ab3dec4438011109a06f43c141bb8916023c38c8f9b0376087c111801f030221a20ddc35102b6099a0a4cbef017e01fe03f82d482472c8436540bf8b0202e2019cbef007e02142c08149000e02fc0918ffd10ea07b43428032824703d4082807f037502fe3658581010a052401f800703da048c1ec80bf06270c4c24484e5096624144c840bf83da1a142de80bf18810f6643a86850e0e00ce3e5878b0066186a16ac6a303b7089c0eac72104ce012c0ddc75b0ec1048e35182270e42099c131804b0cb224e203fc4e5024500fe03f8581007e0bcc0d4c10109de2a7443f87bd04fe075201fc07f144e040471c8581007e13bc42f8a9d1bf21b1434f8f9b0f7a3d4c1e7867b0e1e11d42a187e301521004039863905620abc22c8712807f01fc0808e39000e02140d485bb05aa1b2c178892b055609b40ed803f074a186c0dd83d90c1a2d3a0ddc6e503750f665428b0716390b562c087d085432ab45608ab883772db45a78b9501022de20d4c07f020216047cb8e3f1ea61b2c495801e80ff04042c0808500fe052471c86070c1e0704003868503760a8443189e7148a0f3c5298a3f0ada166c1e28321064633fa0a4ca170d8a169a05fcc2d1792305c22f81a880ff01fc5f78085000e27c471c8925017e150c60081490542186c71c83cf0d0a14543e38a85040a0f646ab42a19c721eea0a4cbef1c7216f43dd8c2c817f15fc5f78581091605e40bb874905aa02e203fcbef010a28345f780850b0a2e0c03f867f0cf611fc0808e39000e) (q (ReplayFast.packedGroup 6 0xb7c5bd86c5004a0c5428e8bf1030e0c9e2e08bec862b1b1401281871712009418a860b1442291c3278a2e862b00944a683ef08ca1f1c2988b6485bf2fbc013c025004e10fc844827d8d8a07de26881858bae17044e34145828a2602013c6c5004e061484481f704fa3d34077828d05be1622172c8c30b820d9a16fc7450b1e1c545ce802d15490a3600a8131092224043a7427d8d8a009c0c281f70d3e2afa139c5dd157907de34f86ad08d226041db83b1022e09f455241858d8a009c012894d09322dec0c28df906ea138c1f788bd029211640e281a11de22a920c2c0250d8a038e5c4806d8b822e12013c3ff21120dfc0f680e300da134429081850c16009c20b81f7209a0b940e4831483ef1a1c1ce850e830b07dc4d4402781c601b429084d103da009c0c28db90a5e07244bb88f0830b038c268802705f20454036852103da078427a8cf918be34dc45482df0691009e34f81851946122c013890f146d061603681ed03c206147ef85c70689009e34f8ca3004d06161be85430a5a31846d540e387fe0784491827309c6162408a857501c611bc24d849681c70ffc071869f06221fa413985890aea104c146892309c6140c08a81ed03c20614297844308661f243c681810f461f5465d871512c6072441d41858aea19ec23e818503021d142c787150f3a00b41a1887311f63f5a0c2c185229e00547eb902d08b614a426f85471c3e026402885ab064d09ce1ff892304e613d42348575129e12aa139c92309ea038c1ff81ed08d215d41cb81811a561d12071c3ff1246078413984e3022a038c23784971e9a126e2ee8442892f3d3431c88d719f618748ae40e387fe248c13984e30a0607b434f80e30a5e1e343ea84971e6241442948f4d088622544b181c911e1125e49184e31e9a110c219c7cb0f1a1dbc3ea8433112a14b44e781c912b9038e1ff892304e6138c28181ed03c21a7c0718f3120a214a42ab878b0f9611f67a6847c81c70ffc491827309c607b40f0869f1e9a038c23ec6390d0e07e463140e38a0640b429480e284e709cc1ff446f9152182c0464273924613d41398468872f200c2a1863908de110c6e483970d1224c463443979b721a446e488930c2e0e5c47a446f8a86078423786890be23182237d02d209a1b72139cca31a3609cc66f446992460fd42c343ff83da009424c8b7b07fe00946fc8b7b080a1bac23784e308d111be0128375087d0ffe01284990dd607b41ff841706e611a61f78459a09a2e2220bc4e30e71105631c8cfa87ff126401286eb03da29f434483ff080b14844b043ffa05a413431443fb876a1c621fac69f076e129c40b43ef8d0e1a2454c432790e623ea012c327004a02142e989cc87b31f7475243c3a186142a1dec6df17660e941f3880483d30e140f4439d94ea0d8c473437d938229e41b188ea86d30d8c472406d80da24a2193c6c5004a174c19343498f1a1f544df85d1138d009e48788b50142464c013434591e20d8c53f418d8d0a0632198c489068a165a194c4ef091629847cd43278b96272a18ac5d711e90b967ef89c3139624a4290904c83ef21e44ef41b9938629ec1b188ec80db22ac1b18936807f07dc23a403d81f20682013c69f007a0d2a012c03f0d9202140038025004e00fc362915913e20a3c58e806d172a0bc45c18315172206e41724315800e1b147d689f085cb15bc30e88950faa1e7c339826d207205e4499850716f106e62968b2e80db0c4417885f51e920a0c03683910372135a01fc085007e2c02147c37d150900fe00385cb1506009c01285cb007e0c9419385bd171e089c6fc888d1946138c0a48b5d0f3a0eb467e403f800e00fa09bc69f044e37e41a58a57001209442d784cd003604da0dcc1750b4a01cc0594149844e001c1478e0104cd04ce04c83f508d216aa057cc470a2a30ca03fcc470a3e2f3a013c07f004e02bc09981490d8a23720a4c6c70d8a37e427185cb06921a143dc87930f961dbc0038b5d170206e4541413380fe009c05781330d8e1b140a485cb132505a634683130e32087c7f9834d06a221240df80ef00ca3ac43d941498d8a1604271803282671b1c3628581044e37e427181331136140c1988173099a0522099c22707fe22341c784cd0b6222fc743898d0a7e04cc28040af80fe1b1c013807f06d20c5419486c50d3e00943428227015e05a417283490f1a1f0c3b9839d16de2d8c4b9881f086d0e763428349072e2a2423287c6872f1e343b98b6b0dba2ddc348848511221f7a172c82705ca200a1b4c07f06d20c521bacca306610c56362802509ea37e418a436980fe009465183310d8a009c1b4837506ff2e042e08b7c86eb172c3428b6b171e1a442988349172618744494369804a1b1434f83e50b96122c5c0851f0a422d344b383750e690cc6113888d0f4e0d2c1b485b482d31b142e5802511e9009e03f86c511ba01fc013816882a7138c24489050d1a160a013c69f044e37e42bc80270b5e131426686370622054a0b4c07f0d8e05a403f86c50542125c18ac0250b0213d4019416980fe1b1c03f82a10d8a05a418a83298d8a16f45be8b730d0a2d9c5c786070de10c56012807f05421b1434f8581062a0ca42de868516fa2d2430687c90f1a1d8c3c3860d08be0eac20a83e711163d62194c5bd16fa147c5a4431589160b547bd867d109a) (ReplayFast.packedGroup 6 0x2d940128b7b028a039c0c981450311065e61c8c11178225140828bf083271a44012881d0a621ac4160855507121e24128877512ea2d5a0a2c025028a039c05f84ef004a065c23a8b890a8620c43588db481c3009407040e781ce1b1c0128145828a2e22073c0251712009c0738193004a2d940128b7b004e039c05f81a903b6062601280bf027e0b5428e8326828b17541ce40e78d96009405f813f028a0dcc0ed80e7004a2d941b982d50b8230d20a2c0bf164213bc01940e7987230445f888a1113a2b1c0c48c4a817f02fc07386c7211204dc2e08640826f1e945c840e7817e0094363843c81c714ac4f140bf8d96009c07180bf0d3e163c1f285890d5a159427a8ca3028a0edc68d816f0e520e62071c375004a038a05fc0e7026e009c48f81e108ea089c27d80bf00923512113c47521121a7c2c78f4d07ca1ab431c880d09ea0bbc1db8f3b003e274c2ac8181021e088e2a188c881cf04dc11184fb0b3e18f407342238d3e163c35683b109e904de0128b7b0dd610140128b650d222dec2988b89156229542ab83890f0a370c2e88b8517160a8409b41ef83be09da0f1c4ed0b3d009e042802683bf04041d88f3e839726fc53b836311d1071e4dd836914e50706097835283570d144e34185818a3f9204ec09d00f5009e01386c9030a422401386c7030f2e442e08b96830b009401380e18d8e2e2a057c85b0d7d009e042802680ff27141b28a7c804f0d0c0138a85015e01fc11c802708260ffc00983c3109628344b480e10d4a123c097833116be06143f69089121e077c1fd858c81c3009c03f841307fe004c108823912d20f0c1b180af066a22643448a0d136203843f6869110d6219c42583c50312061c5af88c509160ec420084b4831f11ac21441878a621e346d588931d261dcc0e581c7058e18947258487098502be0138a850826009c1ff8013015e2de44b480a316bd02be03f802707fe08e405781ab109502be209802707fe004c1e1807f0d12009418a80af047230042a18187141a26c4070844f0fd9061e1be84fb030d028e076900c80ff028c0128027062a02bc28e852100fe063c01380251716004c3f4800d0b2e134a0c7c02707fe004c43a82a5001901fe62986bb00fe2ffc3f282a50a721c9a057c0af0e3e004c37c40a3804e2a1401380a313990616308818e81c3184440440a381c2009c1ff81c1030a104c00980e70eaa3d3400987e90d4a028c1888bcb01523e0411181ef030223e4025858f132e046417a81e3133507be82e846b15761032051c28d0e2a028a073c4fd01cd028e24785df025e012c7b980a31a5106161ff81850d46089c4894185804e0ffc18a81850026283427980e707861a241308f4d052231245b681ef16bd0a463f4809d0e8d09861e787e900263d341488b6d069604ac5b684f304c2116c3ab804b003d0d2e279853104c2116c36d87571c8e3a2c30f834a84c314c43e28b5f0c0a420462b41858d12296460e826117fe0e0c15a87db0f9608240c28a8c838303841ff848b038234ac3f48719003e28b421d8131086206042634413862a009c5cb41c1804e03841ff82a50d120c5413080130fd20f0c43883a5082614c40e08bad1482261a209cf4d18922d3c162c45f0f8d09863448a59183a0e0c13042a587623ddc4384261817e15243e240e1804e038454240e783c2039c08a804919f107a61d282c481c3009c07089cc835742247fe40e1804e27c40f483ff0d961fa40d582a5147e0384302809d082630c400f82610256196c6008416854b0a94296845d0fd2027438c801f0256293c20b865b1189105e5cd841708b627ec1c48d2888bb1fa420982a59e9a31220d5cb790d121e343ea87870fd2004c29687c70356116c5a7809d0e32007c0958a4f0826105c32d874f07123a4c36185990cd22fe415289a0882f150c27983cf0db5104e21a899887ff009c1cec025171507a60138315172e00940138b8b0fd2004c2698b790a5a28340f486110c0a24cc5ca839d013a098427e80e7022a007c48285431a2507a634481e911ed0e762ba8f82872f182c506437d93ce0d8c465433186623ff21a1c02717050c5601382df8c8a1b2a0c2c6130aea221a013c185142a061416f86c51316009c0c282df062a1b14844813f0d3e2e3c5ae8a8310ca21840c48a0916d50c56012885685ab29f442a8859170a2d5c0c4c531056a034484087db0ee61dd4233845d04123a943b487890c4e3f042ab80ed1ce1061e0ff8d5a830b06240c3908903090ae62988348831300940c385d71389061e362818721120dfc013818717de42243628189131614740ddc5c116b10626013818703ea42245f786c5057206245c782d5062a14c40dd82b5074a1f6c78a8209112a457218aca330c0a3d3460c42d59e9a27820c4cb8f05aa1a0c0c442d58d0e1a2454f41898f961ddc0c48b5c8573061c0138bef211207d436283150bfe182c232834306fa1a4429882c10aaa0d241c4878911ae240c3ba857505720b521becf4d14610d262aa8fbb22d90d0e2ff860b08ca28ac2aa87870f0a1da46e1916d148628e45118a251e290c560138bef0a5e009c0c381f517de422418a834908ca17041a1434987e205e40f643438f8e14c45b34315862a1a1c34485c115350c5623285c10e7e19543e34187804e061c2748acb0d8a00ca0c3c025004e))))) (q (q (q (ReplayFast.packedGroup 6 0x34019869f0d5a13bc423800881170214006869f1b4a0d32042c02700021b141144033801a0004425869f006615cc84a86ad07ea13d2019c0010372212c36284d10d3e072c00681ab0d5a14c42e887db0f1634fc0e385d909e900360068001004a01fc5c5864d087d00360048001004e009403f8b7b087e2d945c586c517de2d5c0068b4707520412006c48116f614745c48465087e01e429887910aaa0e943c386df0ed200fc24f81d701ca322a004c0332112000401980090d8a212c006812f0d4a243c2c6800100660024362800d10960cc401387e9025e1a9461780ad0622022c08c80dd13361f4c0c282b0801b000401980090d8a02a437e808d001a021406186a3212a15cc1d285310d22096c4bf8e2c8187002400086c50152023404180850902003437e80d10ee61da42e188c7093d02360199089011902a66118b6c811b00cc00080090d8a212c1a9812b0385002600487e90065022e08c80c2810b20945af400980664224004408393aa2e42004c08d006600040e080090d9500d62b08b9680131a7c356869f00020024188808b06a2002434f80010622009c04590d7071e00cc1e7808d01c202a40418475052a04ac0ad81550e0a00d4034810f05fa10bc5698643010a270a045d00317c20dea004c0010d3e02a40198009121e1632004c027000200cc04680a90aba04b434f858d1e2a19f40048989011503863e0815901ba08c46a640a98d3e1ab401380010066023405480831c421a7c07083bb045200c486b8fe9055d03860008033011a02a4041811901ba3cc40b184c91fc903763e0815904620c22041c027000200cc041808c810b11dc12083e10dea0adc409880f13e5020e34f80ad010601dc04282b1085a0b348b340838e32020a056c3fb076a020a054c03b0d9610d4547408d811a4224019408d800207da006c72b001902167bb89a28107007c095872117c20d3a01dc67b20b61c3a019c001004a00cc03f87648067000401280330d4a206c03f843f171604bc274833107de2d5c1b9803b091e178c7a190b90a820c44636403b804a2dc403f8b8b087e2e245bd8465007620fc274812f09060a7c03683e701ca100c06185910fa6109a036c52d1c76407201dc46510161f1a019c001004a01fc1ce802500022dec5c48b650d3e00cc21f881b00760ca41b983ef16ae01b415a87db0c8e082201dc02516f62e242328b6510361bfc01d83ef16ae020c2f486910582198415a87910c1217fc2aa87db074e1e1c3c485330ed21dec3ba8fc1097e3cb4377875d07da450c5b8406d96ae0ad43e5403b804a00045f7843e806710fc09f8b6516f61ab4277837305a9000604280010d8a00ec00980328077009c00082f1015200cc84485890b1e0ac42bb880d00ee0e84415801f0cbe44cc22b82188067039c000c085000202a436380330076139c09780618aa6162201dc6410066422400086c70b8204da019c0e10003462c054800103ea1b2a000c027015200cc01d86cb21121a942c78f4d0b121ab41d2867b0ad6138c08b83bb132e00c417782af04da343c1bf81e10c7211d40368061015a136c36688fd01da00040468cf7115a3442046c411011311945a6406da23a17044ab40618a5e21f40308fd700da1f1c22188e1086501b67c582d11fad018643e8465011a06945ae403b8d96009c054803313ae42242c78f4d01ba1c541d283b502620a343a780510722043c0f2905d14ca0454439837f00c223d4036803b0bfe23ca036c95700da273c1a4406d88ca447201dc8cf0f721dac04488e6806700ec1ce80a90c9a02a423a8025004e2e245a386b1024200cc03689af029201cc0d082b1028b06c4106403389c637e40194121804a2dec0f086eb10363174231403b8d96009c05480dd0c9a1a940128b7b16ae00ec0908a491ed20ef45d98b7102f2123c1fb846c824301e453286df023b275c01f403b96f622f41f781150dd61fbc40d8459007611e45c4403b8dd607845bd8b89103611643298cf3007611342db865119ed00ee5c48b850c321a3c67d812100762dc206ec6a50912138c5e88a691bf224143468ffd02a605a408840a9810a009c05482f1023a16242c7882d1e9a0ac42bb826314ba00c400f80dd06ee346a08ec0a901cf1b141ce40a9810a039c05486c72112061a05fc28f231e29c2054c6cb004e039c84480bf0d3e163c7a687e90b122fbc46c85650c7215ac0a285df08ea2e74025803104ce274c15780a904da0f1c11181791a0e058c08e82e50c720e940c4911d16d61a445ae84811c460e4c43b876711fa136c3b88323064213042ca8d0483130b941d2818916a21a1c2e08c1311fa255c30b901283130b9423a86390d2206ec2408e2307261db43d1841915020c8c190831f034a34143248d00828b15ac33d83a50e2a04ac68d83890e42083c01381450312302c60a8c1915562f5428e868f0c3a1afc3ea8769093a092c4a1819313090626348819703121d9c6e18ea50be61afa0cbc69117d207e45fb87b11d4a1e642ce41899c4625640ba846c828b05142e08b6682f717fc3c6414587121a440a287d50ed205ec3578189090212843da83230a6e27940c9c179232506262e08be512be23440bc846c82f705143ea87691c4617040bd8be4828b1a4475289511f6230f2073c0e70d8e02141ce40e781ce00940a28197004a) (ReplayFast.packedGroup 6 0x406589490392253c56e80e90192078418e81150b1200042b985750d8a2cec20a41298192000428f8521001a04744a4800113ee2b6a08ec085023a000436285cb15d5049e3628aea823b000457241118c2603fe2bc915f1c0a3cd2070c4e30565032e00088da80cb09c4032900e81931b1c042c0e10185015e778805680f71aa4039c0010489016e342860f1ba501562418508805338347928e0d00aa066c0148073195a34ec0a7805b01fe22ea039ce0d00aa066c014800f02ba0f7469d8a6b002a22e407f805b8052003c7068055136a3cc45354055801e015402d8c9d04a6352a02dc23d048e324a02ac02b1dba003c02a4029872a3834014405584b209246af404195d618645734029820a1b1403d8041020a2dd414580291bf23afc02a8aa31fee013c31d808505a6356202ac28b020a00a46fc8ebf001e0444064861701963a8c6ac402980822dd47e5807b00822dd40428029008201ec02d800f00aa032202dcb7505b618ec7744055822201ec02083950c26186402a883d06ae059c573863b1aaa0b4c16687d300e5015608886190c260e545ba8a7f1aaa3c8402d805511c50216145800f1d0e021406480cb0c2e04468a98a8281972a041ab8ae8819335bc11e8d5c810b01ec0208b7500532a8c0b3863b05a600a203dc04116ea0a2c09481b5073600a6166805300520aa4039c29900b726a44ef835713d10106082800f010a0b4c16680cb1546032402d86c70f8201cc4d48041053101ce03982ac80b7021416682d305560e5404282d3059a003c065805b16ea26a414c872900f5032604282cd05a60aac0828085001e0b340658aa305a60b6c49e816d01922a1c363839516ea03bc4d487af05310326017819680b702140508017003a032409f8135192a016c0cc8110819300740078085059a032c08288bb023a032409d411d83ea0412064c13d0d8e06643e04085873618ec0da816b0109003e093800f1bf20b82007c127001e032470d811d0192066c0c98172832f0aac14c89a88327386c4e44173824e37e411941278ffa032470d808f1e8a066c091811d85ee0aac4d440c981921ff408e81239e963aaa08ece1b01921ff40478f45024609343fe811d1aa5048e70d87fd011e3d146bc811d92423012064c0c9001f0b2c36287ab001e0be2064c25504b2353a047ce0d0729021602d883d1199006e2c98568801b003400d80230d8a048a006c503001a0a5400d80ef097a264c06483070a06003414a801b01de2abc04780848037140c00d81791135006e44d80c9003612f408cc3f70d6e0e2c0c986130d3217ec294826d1c86241c78b40c980020462042c27100cb185c35986b706e2049c3a186670fba3ec2006c065001a048a032c0650a3a0034000884f000e246a032c00d0a0600040848820801b27f4362889b0a06006c0068187019221247d480650592021438991671516393a08cca5115b9006e59f87bf1689003600d800d06cd023e1c584bc8037140c03c808f003500360478503001a01e400dc01b023a01e40c38179077e005c4e9401b830e1b7c5d983f3151621247d489d703621c4a006c00d0b82230a006c69b011e140c006801b14ba04642bd821b05d20ac40398734823316bc2d9845521e5006e0bc8502801b140c0bc808f0002001c281800d02ee006c33f831b0a2607cc424811880372a9c2818001011e422434d80070d661abc4248909103a0d9c3bc88d50ade1a4c181861700361a04368847f00e61ed43d482a90f5a1f543d082dd0cae1af42f2855108122d1200dc17713ba1d6a006c00d154e05dc4ee801e801b001c00681770635003633e869b002e07cc2d7800d00363f443e6854b04ca2b2c028408f9e9a023c34d844d0a0606a40b987cc811f140c0cb808f03530ac41558073152d023e28182ef035219ec04783f70d32085c2258bb28353144c0b983f90f99065e281808f00f20fdc8238bb308923da4545408f811e20720c9c6930d6e0e2c35f87d50e7a3a820c4c5c10489061e7a687e90e2a01e40ba8a02812302c4048418584f60ab20b4c6850475056e296914313b6224a0acc0010d9d054e34886171659001631c82d91b7e0012070c00701c10526000884e828b14c449f413780020d6c5b64131843a07cc1eb412f8d0a0fba071c48501c504b627f854282573a9c0958e910406279a095c9d91d222932090c3c32186251a067c10718e62a3a008c5750fd60a0c78a80cf0022250208fc663133904661fe84510ded045e3628104821f00042e4410580021ff2073c1cf13e903860008510802b000409f81c5002a3a741b040578342035c7004055904626b453e81ff1409005602b8055012a005409a40dd8062280a068c6c50025030e00085c4815b1a241c287c8815308141008a63000e26da046c10103b20682045c1011e7d0216050809505f9020e1868cab07be329a03fc0071c360f5c16b8f4480cb02947604035828a0682019ca491ed1009e4da811f137d00960d081b11bd1003622b8ed480033c6c0004009a182128a000c00100121b1c013802521120032013c0270d920022013c00100121b1c04185c10069003603f8b8a801300340048a1b001a422400080270d4a1ab4274827c804f0034844800d0012163c50d8033001a00043628f87001202140458027059a0bf40eb8065116e27b451b4027804e)) (q (ReplayFast.packedGroup 6 0x1f208fcc1b01b5045e02281b081b703ac08240d98002045c8448818819301144de80070046239c0a480c916ba03645ab81f50d8e2d440068b550b8211945ac81450152184c08f8b5a81b3057c064c0c9000e01144de40c98d8a0522041c3f1030e201a027c59f0d92113c27d403b80761c32022c0d906be020c02280db009e0b6400080c90e6e08e470d808f1e8a048c7b282ab0249020e064804f047200047ae40458002013c06487370472036c06c835d010606e419686e9008a42542e688ee8107032419680db0002013c06487370d8e029404b847b045608e40478da70bce049c37480450105049e06d8001009e032411c8e1b011e3d1406c85d70dad04965cb8c05163a28343eb8b948247032402782390002048a07dcf651721032606d80c901f503166d38964809f092464780db019203ec12a80d9047200047068d47072a03142f5804f066503ee2eb8a8281b7036c06c835f0d8a174c5c540db81b20d7c0648c1b21c9036606c8239020a248407440c981b6032206cc00101b1036e000835701b3175c09340c984720612023c04718f102f61818730817311240d940b78d0e3c0a043c055077a1e1c7af40478e860f62020c67b091a122c0e387e30e06007a011c0c90d8a008c1ac8a830b9629f42e087e6804704fc020401b8176138440a9023074602dc02386c9003615d40118eeb01b203d461384410a75008e2b3801e80371b242709023017600042448023042602e405e8569003639bc26c819d0d42077414584551432021a05ec4e1016e011c10986c9204602ec72a81248173084c81180bb017902de36480bb00722004811881509c2122405b82ed083a02e42758e1f003502e601c80bb10020e8c8118815000202e4350857914ce072c06d87410c960c6a05cc8150072138405d88012046000405c808511fe165a05cc6750afa17bc07d81b4816f02ec01c8801204602dc05c80bd8a7a049205cc039102a108c2709023091215a405e84d90d4202e205bc0390852157c01c8429102a13842a290d1091222c405c86a1016d00e601c808509ca122483084ae833b13741e684d8807300e4042419784de065c56440f980f200fc36f40bb8912073c08580f9033a072434e80b7003d01467798051017606820e7ca690391072e2be88fe839338e404241c78afa0a043c741c3905203ba0e0c6c110de061c54641bb812e3ad20dac1bb036906f61df8031056106ee08a85471ff212244c141b5836a04520d5c007035505062c0808b011a09d450984230282143448841b991ea0d7457541b58912082a00cc383003106c60008aa2829b149c0a641ab80021b520d4c0010c4106660008bae832f000459541938a2e26920c2c00112a505de03d8ad4800718d4001417380020cf20b5c03105450536308841a828f0d04267414385fe101a02ac7690ef6015209ec603203504a60008820823b270c0008e1d15c504461758184816f3fcc15740a98c2e051204ec0a913e901ae2b78678805f000422940198c221ee2005c00b00321b9a005c02f0d8a383461d81110d9205e40f680190046002c03580b70b5605fc215865d08d63a2c04e85a3027a389c16b8129023a0dea09ec265020904a61128104816f38340b3400b9c1a0064005402f80321b147cb809300323e5c36280b7005e00ac216865d04d6041205bc0190dce002e0888179028e002a049c107010900667068018805b0b3c0424019822e0444364802d076200640c083b30e2e05e400385ed028e06f4049875906a9024e01683b100320ecc00381470bda06f40c0801f0d8a050c235828510f6008c5c88023016d00b60168093051205340188746805b1b1409e800718760444364817903da060438a816b02fe00b40b98017006210a4627846b116621ec1128023049e168c08ec67f023a14a4094417383021c541df402d827a04440c08715077e389c00b802d0c4609920b5c13d000e051a0b3c2e701a505361fb809302fe10a4143846a828704440bc85ab20da050a0a3c14701a5052e7068104828f0fdc173414388e21f84214413d9c1a045a094cf7b1efd02de54285bd1655024e1fb80b70bf61d1c0bf862f012611ac38440a981522c1208ec00d0f86370c5c8889517290446706811105e2045a088c2ab023a04a4088817f00e209ec153878308d6197a09dc2b1055601dc13f801e822304740bc85130cfe04a403b874b1cc60444175800107ad04460948077022104a60bf8429189e0614235411d87e605fc3888a0f02231d2c1bb82aa81d74224000881881d3000457640c9827e0212020c0c900022b8c020811c81970444574406d8fe63552020c12901960004074804113ee042456e8a5b01d61c540368adf0a621a4486a813d0ed2051c3a9406d80022b74042812901920acc5038aeb08ca01b40bb8ae0808301040008ada808303a4042812901960324000813b038a053c0a58c1b14b6010456f82b301c2281c56e847515d6117c1d48609034a015c1928c9080830004042845f0082051209ec85321a904ee09d80850252032c064800115be038456e86c50752300c22f84750f0e1da43ff84a514b605340a1896f191231f209dc1290a62155c3c28dc30412021400080418d8a422402040e981d2032c0008adb027600044a481c9010a1a241c28463024d03a600080e90277306c52d40e9810a) (ReplayFast.packedGroup 6 0x1c5c09281590c1e006c0ce82590d0a0244058818f00fa1f2c3c080ef01c60a6454882550d963b3c1f38dbd039d0596048824081c700740b240b1845602c4048807d01c609540e1828509060034365801b01de04940ac860f0d0a15e46718ecf0c56292c14483e70632103c12c8dd281c708fc058c09103860a14071800d003604940ac860f01620eb412c810f031908fe00d809101de08fc11587170af2309c525423f81221b2c00d80ef0c5608ae14680910386038c0ac85bf03e5070e04886cb003603bc14c800319c63b3c14482790cee12241e5907c838301140f6418f845601f20b2c57d02c902460ce8090806300c404241718c320a320b3c51722fd059600f8289150e17f422882568223006c088827a827b000410641258036085a091c56b0cce056a071c0070252006c0038c3b001a052410b801b0d960964009815900fa183c3e587810ede20dc3c3812281b7001c11340bb8d9208f204fc36b0439012646987a9090a073a00dc0490036027c1858090813f006c024832d0123078c113404980fa012436540818a2a021a024c0910466024411580db00360564120809f044615bc024877d0efe1e8c09e826d1e8a0dec113808106220a14092821c813f14b406d809f004230dc14683e70c261a3c4cf8f6e80930fa47b7894b1476091c05d8b5480371fac7068049044601f4071908900fa01243f58223030e0444146823f046615c44538251039e006c06440e3830e04a4039802f21120a342b88615068e038c0a480bb039d04460e080491649024636280db02ca070c08880910162007a088c6c501b605940b38079022205c40c742a5875a056207dc26d01f63daa04dc09b048d0a8e5c785bd17110a6614c828c8457145428c822a8543011436281f2853f0f9c767828c84fb05ac045421f89fe12520b9c3f302e507c61fb817282ff05fc0b9417d82fa05ca0c0c18102e503762498172802f005c06e40198d12006202ac51700a900a60038028826307c4098411f8d8a047a027c6c5009d003e000800e8263087c09841898002062213bca8b077109d601188f4814b02942a6414387d214d40a142518ae20fa451e423b84ea0212114c0d102b102063648080842309dc04241e9863a0522083c41916223ec203fc07f0412149c017807f0412149c14f407f810a01fc128821109da09f40b990371f563d5c20e843880ff08443648251045208440f4830b0002021403f84ed020e0f4a0f4c25103d208ec0ac429389da21fa114c29304221b240958228853f001c0694203800e080a149c28d05260a662de8158852708ec128427d8a360822118c011044508a61148527046109460648525041108ee0d982108473183c10b420f860a0c0c10741cb8472081411d414b8dca052a06dc0db02bf01140af40db86ee20b408240d3808a080a024c41f01b1002e06d80810446056430086650016093c12887c90f961e8c3c580d30092059c4aa4049801605cc0e5819f00923e7409440d381b6199411181590c020204127800b04a21f243d1827d0a86034c4aa81cb084a116c3e3812883970e842e981cb05e207ca0e5c56f0c02197c56682aa81030204179808482f30b0c0b940818176088c06d81590c0219940008081017e00bc10e8241048a072c28f82ba810302ec06d8159046609040e582230756020403ec17902e500ee276886d00761a3403e413b8f9a04ea148d0890519078e2e781e282bf173c0af40fb8b9e03ea04dc5cf01350a3e2e788f68383173c0e0409d8b9e0272024c5cf009103a62e780e881cf173c073428d8b9e2e4205fc5cf017d0a1e2e7918e84d3173c13442858b9e2d7a090c5cf024109fe2e7838080bb173c02e427d8b9e3002108c5cf042109ee2e785a284df173c14942658b9e1b8a11fc5cf047d09862e78c0484b7173c46342598b9e27c212ac5cf131d094e2e7912484a3173c460424f8b9e4562126c5cf0d8109262e78866848f173c60642458b9e2c72120c5cf170508f62e78b968477173c50f42398b9e2a4a119c5cf169d08c62e78bce8457173c5df42298b9e269a113c5cf1509088e2e78b94843b173c576421b8b9e28a210cc5cf1489085e2e78a0c8427173c4fc420f8b9e2b62106c5cf13e9082e2e78b0c8413173c4b442038b9e27420ffc5cf146907e62e789aa83ef173c4d941f38b9e27320f6c5cf136d07362e7839700e500fe03c8fa90dbe275c178803e82d7122c0b94141839a05ca066cfa9109209fc18981db0dbe158c066865d01f102362148a1d0849022e2898172806338e4080858103b23394276808b011a00c40a0816a83d3172c03941198a2e148c0b98119005d0796364807283c70c7436480730b962e2a0eec9071c65065e6e985e1112505660ac8007032d076e1d98728839f072c5b581cf16ce172c8448b64839f072c2e08b6a83971b140d5c1ab026d071e02289c2837341f41f141b5867e111c3f841b383c60212018c4ed04ea02340ec808b142619ec17680310f9e17f43918569051214320cdc045033505ce0b986c516ee06cc2e08b72836742248c28b770d8a05ca0cec30b033903ee309861901f506c6276803a82e705cc0038045138106767d9808482bf001c4e6412b8b8217545c8407b80f62c62093c33910a1043e087812a810f14b4043412589060daa091c4830a5a07a4851407d84fe))) (q (q (ReplayFast.packedGroup 6 0x32401b821701b20a9201cc00104c100de0af822707060a5406483a51876002401c807f04b61ae43998037048a019e00c86f3039d00de01b81ea807303241d68228806f08142c78158802308042df8037053e00e2004c00900220114033823d023e056430680da80cf011410b861101b500460af822700ce0204035836f00020984008806902b218041118129029201b41d682090496028c85d8767043a04dc6e1901902810206008806b00ce01a40ac86010446183c359821b04320eb403b8ecf051a15b434787fb01021bb40ff81410a5200041b786b501ce08340ee838c81030c1c09e407787ce20140f8406b80ce1b2403481590c1e1acc035821b042608641d6801903fe120471185310ece00046e18771041a01c60938ea480db020403c81f1189e06f4215406b80360912034c06b00ce01a418e80d880d73d341118605042d01a60338227000e0a82033c0090479004605d80098012153c16f40098c8a00240088109039900463038159030e02c2004c60b042e181c0ac85ff044618240048227000e034c2ba883512c9002600880090331004618e80ea8013181c0ac80110bfe088c32286b303d2019c2418001041209848448f1501da0a341d2800880cf15d441a81f1014a3df42fe8281003e03740be808b03ce01c43c140599c0a00ec2124017802e0efa01dc1b508e9006e70680110076002c00d8209003605641118601044e1a1403f824f0f721dac06483ad049501260ea80c880170084364801102b200ec11186010d0a006c03f802d0092093c0058241005e20240e74049812638f201dc14b0043000401d90a700921d340104049816600ea010c03b01660a0c1bd8317063230dc0108451009201640bf825700ee007a02cc283186e0084228806d1bd60aaa024c28306f601a438b403b8002088c11e8617007600b400881590ade0934342801b00fe234c0338007044e093c10480ad0f861ee402c88930f46370c1f38529020e01ac33f80490115019e00890be807700ec00d8e0d049d00ee000823d00220564111856f049a1a1400d807f052a0dbc3e487c30f721ae43d186d31b861cbc3b587010c2e106402c803b044e08242e680c900d603b4195820703fa02f415f819506da069c05582490e36019c32b40bd8d0a40443348ac48077001c18581070d260702008c10b0022000418e80d9017a0322008c31d01b2006c1298689063a01fc0088223018600ec3c687c3062208b43ea879b19760a32061c2230bfe01ca01dc0bd0036093c1138011003601fc344878d0faa088c064802d01c605ac365803b010902f600d824f044e01fc05e8209018603b433e858d074a069205ec231017a089a061c0110446006c12782270d1201fc3c687c30faa1e6c65d8290817b17fc1214019802602f4364801880f719bc33c401980020874030831d005a096c030830300020c74090807f005a0214082821700f600bc00c872f065608140ac858b2112163c031804b077501ee030831d0d2604a410b802d02920c0c090868900fe01ec241852d0186088c062860f1e9a0562062c4830246373a061c605032d01ee0308001063a048403f81810e2a0564102823900f502f611e8001042e018410e809d8c161a2418e812100fe1ee4397802d0606096c195820502b24224095407b8d121ee4397832b06060872035c66f060219ac083406182be089a016c0e101aa00b201cc06b044500b62448f7101c201ec000806102b2172c1058039041a183c0168007013a044405e82230ade043c33c40bd89121a3401c806101c20a645338717106501ee01680070072018407082990d4205642e58001091202f41118a671f0a1a34072871707b620cc309807b04ca1a4c396838b205502f605e80e10072085a05ec0e10392038403f806102b215bc3008039005a001c0888679040a089a016c0e1000201840a3822302b2174c0f6803903f212247c284af01ca0e9405e802d03ed00e60708039010a0314082403980c2038414c86a10912001c06180391f0a12bc43f884504422ccc08d89b907d6098c1e482f10c7d00e607080610071046e14085ef055e10842fe406181c2018406ac4e5010901867c280d5024a139403040d781ae068c46f811a824b038404240d5824a0edc06a87450b110496070819f010901ee088815900f605dc452820a822309a40488120821f01fc71c80c280e70c7403940ef817e006c12c40eb8c1200ba058c0450162036e101802e816318340ac841f0c1a05643048611020a01cc075821680bf14b43e3401381b6024407785750026000403e80b1050a145c3438125047a087430586930f861ee4717876b02b6090408781f3000e089c1ac828f03b205d438a8233075211840c9805f2081043e000821d06ae042e706822681df024403e80b1050a145c00082230222036c34387c31b86120c3cd821d052232ec180903081c708f40a981aa81b7006c0ce82588027004c04840b18122006c06886cb0422024406886cb03be0212048c1250036056404880b1031e038c03e819d04b2036c07781290c1e042c34287b90f2619b42968b3881df056412c860f0d0a08140e58a7b0a5a0b1206dc01b033a096403e80910162063c077812502b2183c1428165038608ac33c820501b6043a115c60f0d0a048a0e1c285016205641d7823282471f2c3c0812281c7) (ReplayFast.packedGroup 6 0x64009802101ee009c792840a804f002409f8e6f026a1b1402289cb02ae119469c814f19550086009813f1c1a0e5400c832f070e0a6c18789fe802b023c00a401b8d8a002200ac01500360ccc0aa80288037006c00ac021039e00240038019002a011445d80cf001600347df8007008a002c4e14021801207140058007008a005445d80cf0032004c0b180e5138603247db81ce802b011400380270032001c01080151a2e057419940218032002c09f80430536102c0f0810d09e9006e09c8db3113d004e4b78bab002500667068001000e066a009c3331c1a001c01580f300a602540c140119bf20022005c6c70013004c00880090032006c00580410475002e00d80090016004400c857520b6004c04285670361006e004800b0366004a00cc00b002600240d982230022004c364801b001200b40e7823d0466050c0b580190042222404240198012004c364823d005a073c1118233028605ac11d40138022002c08f86ca8023057c0088233002608f410b860b001600241d882270d1209640d98009005a073c12084650f8a01b403f4013802200641194011844e1a2410b8009005a073c12c800b0c22004436480d1048201fc4044011842e00c410480130a3e0042009c259042e00c41048611044e1a24004802d039e004c122800100d20042018c23d0c22089c0058527015a1d8c2308189029a256c146401980160024016804e8023002c004808503de04a2005c1590016172c11e400b802205643428009005a073c00582330c1a006403f801b04fe202436482408033002400880191426021200cc0110036002c1198009005a073c120851f08be00e4160401182b2002c119860d001200b40e7868500220244122826f0032090428f82bb01d100660188011842e056400582330c1a1a1403f820900ba006400381f302d208f41d580108033056400582330032085c02e822702b20814004807f001608cc306803700f6021201bc159001608cc306868500fe1f0c7178009005a073c0b5802f8a6a141200cc05d00fe1834004802d039e1a144048240801700bc0ac8685001200b4023805b0016057c1278019039e090410b860f00cd0066000801b008e057c1278227001200b402d800b04aa04b403f802f02b21a14469806b04c20e5410784851b2601cc1e78e051d9e1a5c111400b80c2002c706808080170024030800b00b6011c016827b03e200dc4268019017216aa040c04700120184005805d00fe0564342878d0ee6016c113812900120184005816b008e01fc0178159005a085c0e785311ffe420c1cf406180c20c7402d8001048a098404040738d96016e0238009005a016c00d809d00c201cc13e8e05013501ce364804700b6006c0ac80730c0e024a04ec04700b6006c004802d1df6026e04d8244812705643428009005a073c104825d0489016e0af8159042e0024042804700ba01fc0168293000204dc4698227012604cc2be83cb0136091414485fd07ce07c4242853500b5024e102860f0012017403f868500f6088c004802d026e017403f816b0a6a024a023c04700123d041134031801200c40ac40679e261dd421b404783c602441228009005a073c1438241013a085c01c8159060a1a440238067053102761208091048a002401681cf00f200041308047010a06141368101124e0bc481c406985760872017c061001200bc048800104c200b418e81e3026e09140948ea50faa1cf469840678d0a183c138881100d2088a017c00902be05641e0809b048a002c10b860f044e02740b58205005a04dc127808500fe1a1403d81290a62027c1cf856d0ade0a341118067058a00ba04fc1590d0a057c127807f00120f0404d82450016085c3078001044e1ee43378671013d01ee34287b90e5e13b444484af01ca0e9403d832a813b0024016815f026e14d424283c1013609140058217049e01fc0ac860f0d0a2ce204dc009005a057c09b800106de098404d88410411026e000836f072a0984004802d02be04dc042808109da026c2948f310975026e004800104c200b44698103001205ac042888901ea068c0af824f005a0004469807f02b21a1404d8885005d026e34281f104461804049c96b03c90206004802d026e04a475287d50e7a34c4113406d8a2a05e2033c00300cd01ae004802d0135019e016885d006f07c413e402182d6035a00cc0a11c89002600c823d000200dc03f800900c2094c064831d04b6008410b821d0de602740e7402180c2000410e80370412094c344802100fe002435c87430036091407d8f1680cb07c42fe4021844600dc03f8009050a1a1c104861700d6089c127817b0faa019401c803700fe0064127825b00120084033406b800e175c0f9406581da1a1c3e5876f20222544334828d09460e9484a80bd02b100de000801300c20c740a480090032018418e80ef041e0914130806b0d120c7411e821d042e019411181190d2600dc0b8901080d7098400c824500c20c740778689001208f410e869300d608cc29180b720221d0c30986170c3231e4111855b051901ae0c381e300321b2a01bc6930f86404439d86130c2e00dc78b406983e215e479a85fd0c2609b405740378ab6088a00cc6c901d200240af8c3b003202fc122800d07160af200cc15f019200dc004801b04b200640e784810d92003443b403782be)) (q (ReplayFast.packedGroup 6 0xc008800f00b600c400b800d001200740368b85075a223a00ec531004e0f1400e8b8880132df45bd800915c500761d68e2c8033005c064400f8026006c0074017800e00440218013000623bc2de8072801f000c01040098902001c2b683ad0b72388c54181910ecd000e00e800b0036000c23a800508be0222001c053002a002c0088009000600b4021800f00f20cfc03080170dbe2ecc0ed84ad037200d481c401780a60054001802d0012002c0078079067e0044021801b037600cc00c868b007a24b42258ea909521a9c0d7400f8022010c00d800f037600cc0898a6d04d602d40288a5e801f0044021801b000e01a40024003801200a400e80150036002c008800f08b6119400b800300b6008c04b806f1c9e08540128aa104d5008e008805b0036008c852879d042a09ac1128aa08047004402d845b003610b4778807504d60bec16587b68007002c00a801d00520024007845b08ca005c003812f0036004427a802301fa00dc0308039007609ac0268a95084a000c053816f003d000e1f3800302e620bc0b38ab517a900ee55080f1003d00e6112870b0b6100de1df80588047006c008816103ae074c13581ad1d8e099a00bc00d0036004403c86df17660e941f38277037a08544dc884913ae071401a83d50ebe016c02081730fee2f5401c8bf0801f002400d800b002a00740088007000a055c0dd800f00f2011402d8efd1f520bbc0db80f90ea2005c0a881a10192071467880550f0d003e005801b000a06ec00480150022001c089800f00b600cc02b826a801f006c002800b0376044c0ab8007025e003400a8029003a00ec01f80a70896000c02e867b00d620bc02f40098052007400d800b001200dc023800d0046032400d804f001d008e005801b003a00a402385cb000e019c00680110046016c24c87c5039d011e00880070086011c2e58023804623ba023c011008601c201bc011000e11945c48037008601a201bc465019200340278a0b075a001c3078877031a120410280de8013007400d800900f60054005800500fa005400d800b006e0194002803b00c2055c77e83e300ee11147914009808e012400440778b6e030423d404980160044021801b000e01a2023c01d0012116c06483ad008e01dc04640478092011a004c00b002a001403e80470b96002203ec01b00a611340fd40658016006c0278007005a004402d85cb022a07841ca84cb0fde1bac67a40378036002c00a801d00221a9c0238049000a00242e5803700b6004c477403783761a9c496803b00ba16b433d856b07ae019413684f7006e2bf41bc8c0e80cb055c0358181013204ea004c01b0011012600e801b08ca00260278473039e259c575835911ea0024024404f8022001c02d8274808f001c00d8d9c8033006c008800700661a2c00c82e3042a00b402c805c8053007400d800b000e011c88e897d0d0600a423a8b4d08be0012014c0290d6e021c03e40478d6e007400a801b001600440038465000a11d42e5881b129a25ec3fa8b870152073c016805b008b00cc00c403f818e09aa014c0cd01910076005801b008d0066532803e802b002c003811d008a013c00d8053001600444e5801508ca00140dd80290086016c01d80190b623aa431a892c8033014c70d822f20d2006400e857b043e0194496404f801600440038045022e0474027804300b600340e7801b004e272a03fc011008611d447d8004809f01144e34015802a11d4002401180fe013c00880810b962e12040c5c100ff006c008804f054501ee2328b8880e7008c4784071800e09d2036cb8f08ca2df200bc08b00fa19ec2fb801680d7055c77e847b088a022a027d0ad009d01a60118275119a11940d440678d0e0322030c05316650026590800880bb457c004405b89d20022029c69b0011013e3568008808713bc00440378a5a3022002c009009e010c00284ef019213a40e7848109e2003400d805300b6000401b8aea80b7000401b82b915cd014e0048043009e0014278801b06fd013e0048043000a13bc06484e909e2003400d800f2112011e5c085cb16f5003e0e78001001e120401b404181fe0022007c009039e2bac57181450152032a002c0091bf2002400d8001001e011c0168041039e36a41e28b8f15ce013c6b687f90d5a097c33a80050bb5013e0168001066e0cec6ca8d33037e0a5a023c009008603240fa800f0002073c0278da9078a00240008ae7039e014c6ca805b1ada0cec355804680b70e5409881d080a7000419c8fc71a65013e7f18fc307a236dc6da828b0dc1003e00d80450002271c4da89cb001e18646b68db706760cdc6998d95037e1c72023c6c716f900de01b85310b41010e00486c5000e004c02188ef0b9609d2021c00704ea004c84485c111e1010601683ce80731a142c085310fbe2fd44b840378ee2370c298807080631a3c3488b668057062c7bb4029800e045a013c46505710086010829d123900862e589188033002411a90690cf6457a00ac4651229004e01180078002002c00380451386002400c81c5002a001c0228021117613a4009802902d900660048045000e005401088bb09d21b144e58e0d072a002c00c80291a7631cc004869d08ca13546ca40219c1a0e5402280190016001c09f80211fa6078469d8013070e28042054021800e002c0e38e0d072a) (q (ReplayFast.packedGroup 2 0x3240318481009a012c2c4858f0bbe19ec1d28e230ece38bc00f802f00d60604002808300da21dc1e2869504e638b450185290842022a007c0090972002c00884f50016000c00d894f002601fa004c003039e422400a8003005a00ac008805b0b1e1e7403184f9046d000e008800f00b6073c005801b0032) (ReplayFast.packedGroup 0 0x801500063d3484480090972002c00d8011000e003c021800d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31787 : (runProg 6 (evenMask 217) (s31787,get4 s31787 0) p31787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h52 h63 h64 h77 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4058,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5239 u32 32) u96 96),Z877,Z877⟩,⟨(R (R Z1922 u69 69) u97 97),Z5790,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z304 7),Z4575,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,(R (R Z5348 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u57 Z2086 57),Z6761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z479,Z4860,Z479,Z479⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨Z2296,(R Z7090 u82 82),Z2296,Z2296⟩,Z3458⟩,⟨⟨(R u77 Z644 77),Z5019,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u62 Z1510 62),(R (R Z5635 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2560,Z7713,Z2560,Z2560⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨Z947,Z5271,Z947,Z947⟩,⟨Z1957,Z5819,Z1957,Z1957⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z330 71),Z4683,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1098,Z5380,Z1098,Z1098⟩,⟨(R Z2160 u44 44),Z6832,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u121 Z3058 121)⟩,⟨⟨Z514,Z4895,Z514,Z514⟩,⟨(R u28 Z1290 28),Z5544,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2364 62),(R Z7202 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3534⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5049,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z7799 u44 44),Z2652,Z2652⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4330,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),Z5292,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1996 7),Z5845,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z364 71),Z4764,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2213 u44 44),(R Z6878 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z547,Z4947,Z547,Z547⟩,⟨Z1381,(R (R Z5599 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2440,(R Z7464 u44 44),Z2440,Z2440⟩,Z3595⟩,⟨⟨(R u71 Z749 71),(R (R Z5119 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,(R u52 (R u36 Z2672 36) 52),Z3868⟩⟩,⟨⟨⟨Z265,(R (R Z4457 u32 32) u96 96),Z265,Z265⟩,⟨(R (R Z1017 u82 82) u92 92),Z5323,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u36 Z2042 36),Z6337,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4813 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1203 u32 32),(R (R Z5435 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2269,(R Z6956 u82 82),Z2269,Z2269⟩,Z3382⟩,⟨⟨Z590,(R (R Z4985 u32 32) u96 96),Z590,Z590⟩,⟨(R u28 Z1404 28),(R (R Z5617 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2489,(R Z7601 u44 44),Z2489,Z2489⟩,Z3672⟩,⟨⟨(R Z807 u96 96),Z5197,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1831 36),Z5766,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2731,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4093,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R (R Z5243 u32 32) u96 96),Z885,Z885⟩,⟨Z1926,Z5796,Z1926,Z1926⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z310 7),Z4606,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,Z5365,Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z6788,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z483,Z4865,Z483,Z483⟩,⟨(R u121 Z1265 121),Z5503,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u13 13) u61 61),Z7157,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,Z3489⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5029,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1553,(R (R Z5640 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7769,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z5275,Z954,Z954⟩,⟨(R (R Z1974 u110 110) u118 118),Z5825,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2848⟩,⟨⟨Z334,Z4734,Z334,Z334⟩,⟨(R (R Z1123 u82 82) u94 94),Z5386,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2166,Z6849,Z2166,Z2166⟩,Z3071⟩,⟨⟨Z519,(R (R Z4908 u32 32) u96 96),Z519,Z519⟩,⟨(R u28 Z1302 28),Z5566,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z7264,Z2401,Z2401⟩,Z3548⟩,⟨⟨(R u7 Z714 7),(R (R Z5060 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1723 36),Z5717,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2658,(R Z7823 u44 44),Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨Z179,(R (R Z4371 u32 32) u96 96),Z179,Z179⟩,⟨(R u52 (R u28 Z979 28) 52),Z5299,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u71 Z2012 71),Z5853,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2881⟩,⟨⟨(R u71 Z368 71),Z4778,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6888,Z2222,Z2222⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u28 Z554 28),(R (R Z4953 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1387,(R (R Z5603 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2451 u127 127),(R Z7492 u82 82),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3610⟩,⟨⟨Z771,(R (R Z5123 u32 32) u96 96),Z771,Z771⟩,⟨Z1808,Z5745,Z1808,Z1808⟩,(R u52 Z2677 52),Z3876⟩⟩,⟨⟨⟨Z285,(R (R Z4462 u32 32) u96 96),Z285,Z285⟩,⟨(R (R Z1021 u92 92) u116 116),Z5333,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2058,Z6705,Z2058,Z2058⟩,(R u57 Z2940 57)⟩,⟨⟨Z453,(R (R Z4829 u32 32) u96 96),Z453,Z453⟩,⟨Z1209,(R (R Z5439 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2278,Z7028,Z2278,Z2278⟩,Z3390⟩,⟨⟨(R Z596 u92 92),(R (R Z4989 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1414 28),(R (R Z5621 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2502 u110 110),Z7613,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3708⟩,⟨⟨Z811,(R (R Z5209 u32 32) u96 96),Z811,Z811⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,(R Z2743 u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4138 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5259,Z926,Z926⟩,⟨Z1940,Z5804,Z1940,Z1940⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z317 7),Z4642,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u69 69),Z5370,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2125 121),(R Z6801 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z487,Z4876,Z487,Z487⟩,⟨(R u121 Z1274 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u77 Z2339 77),Z7166,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3501⟩,⟨⟨Z664,Z5036,Z664,Z664⟩,⟨Z1591,(R (R Z5645 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2613,(R Z7778 u44 44),Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4287,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,Z5281,Z966,Z966⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2857⟩,⟨⟨(R u7 Z340 7),Z4746,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5391,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6858,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u62 Z3190 62)⟩,⟨⟨Z535,(R (R Z4924 u32 32) u96 96),Z535,Z535⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5570,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u63 Z2407 63),Z7275,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3568⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5080,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1755,Z5728,Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z7831,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4438 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u52 Z983 52),Z5304,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2019 71),Z5858,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u52 Z2890 52)⟩,⟨⟨Z387,Z4791,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5412,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,Z6893,Z2230,Z2230⟩,Z3326⟩,⟨⟨Z573,Z4972,Z573,Z573⟩,⟨(R Z1391 u92 92),(R (R Z5608 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2456,(R Z7534 u82 82),Z2456,Z2456⟩,Z3642⟩,⟨⟨(R Z783 u32 32),Z5146,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1817 u97 97),Z5754,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u52 Z2681 52),Z3880⟩⟩,⟨⟨⟨Z289,Z4542,Z289,Z289⟩,⟨Z1032,Z5338,Z1032,Z1032⟩,⟨Z2072,Z6739,Z2072,Z2072⟩,(R u57 Z2947 57)⟩,⟨⟨Z467,(R (R Z4833 u32 32) u96 96),Z467,Z467⟩,⟨Z1221,Z5457,Z1221,Z1221⟩,⟨Z2287,Z7052,Z2287,Z2287⟩,Z3425⟩,⟨⟨(R u77 Z628 77),Z5009,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1469 u61 61),(R (R Z5626 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2518 57),(R Z7639 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u65 Z849 65),Z5215,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5776,Z1897,Z1897⟩,Z2758,(R (R Z3998 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4179,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z5263,Z942,Z942⟩,⟨Z1949,Z5811,Z1949,Z1949⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z322 71),Z4678,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5376,Z1079,Z1079⟩,⟨Z2145,Z6811,Z2145,Z2145⟩,(R u57 Z3034 57)⟩,⟨⟨Z491,Z4889,Z491,Z491⟩,⟨(R u121 Z1280 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2356 62),Z7194,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3517⟩,⟨⟨(R u77 Z679 77),Z5040,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5708,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u52 Z2623 52),(R Z7791 u44 44),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z5287,Z970,Z970⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z344 7),Z4753,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z6865 u44 44),Z2189,Z2189⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z543,Z4942,Z543,Z543⟩,⟨(R u28 Z1347 28),Z5581,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2428,Z7456,Z2428,Z2428⟩,Z3586⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5102 u32 32) u96 96),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5733,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u52 Z2667 52),Z7847,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4447 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5310,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z2024,Z5866,Z2024,Z2024⟩,(R u128 Z2913 128)⟩,⟨⟨(R u65 Z421 65),Z4797,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5429,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,(R Z6897 u44 44),Z2238,Z2238⟩,Z3355⟩,⟨⟨Z579,(R (R Z4981 u32 32) u96 96),Z579,Z579⟩,⟨(R u28 Z1397 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7553 u44 44) u82 82),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3649⟩,⟨⟨Z797,Z5181,Z797,Z797⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5762,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u52 (R u36 Z2686 36) 52),Z3884⟩⟩,⟨⟨⟨Z293,Z4563,Z293,Z293⟩,⟨Z1050,(R (R Z5344 u32 32) u96 96),Z1050,Z1050⟩,⟨(R Z2079 u100 100),Z6756,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z473,Z4849,Z473,Z473⟩,⟨(R Z1230 u96 96),Z5466,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2292 u100 100),(R Z7078 u44 44),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3451⟩,⟨⟨(R u77 Z635 77),Z5015,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u77 Z1490 77),(R (R Z5630 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2544 121),(R Z7701 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,(R (R Z2767 u118 118) u125 125),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4070 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z5240 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1923 u69 69) u97 97),Z5792,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z305 7),Z4579,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,(R (R Z5349 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u57 Z2089 57),Z6784,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z480,Z4862,Z480,Z480⟩,⟨(R u57 Z1239 57),Z5496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u61 61),(R Z7092 u82 82),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5025,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u62 Z1518 62),(R (R Z5636 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u52 Z2576 52),(R Z7723 u44 44),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4261 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,Z5272,Z948,Z948⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z331 71),Z4710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1101,Z5382,Z1101,Z1101⟩,⟨Z2161,Z6834,Z2161,Z2161⟩,(R u121 Z3059 121)⟩,⟨⟨Z515,Z4898,Z515,Z515⟩,⟨(R u28 Z1291 28),Z5545,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2365 62),(R Z7206 u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3545⟩,⟨⟨Z705,Z5051,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z7808 u44 44),Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5294,Z976,Z976⟩,⟨(R u7 Z1997 7),Z5847,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z365 71),Z4768,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2214 u44 44),Z6884,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4948,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1384,(R (R Z5600 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2448 u127 127),Z7469,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3596⟩,⟨⟨(R u71 Z751 71),(R (R Z5120 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1771 36),Z5741,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u52 (R u36 Z2674 36) 52),Z3873⟩⟩,⟨⟨⟨Z267,(R (R Z4458 u32 32) u96 96),Z267,Z267⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z5325,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z2044,Z6345,Z2044,Z2044⟩,(R u57 Z2936 57)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4824,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1205,(R (R Z5436 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2271,(R Z6978 u44 44),Z2271,Z2271⟩,Z3385⟩,⟨⟨(R Z593 u92 92),(R (R Z4986 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1408 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u128 Z2497 128),Z7604,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3675⟩,⟨⟨(R Z808 u96 96),Z5198,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5768,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2735,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4094,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5244 u32 32) u96 96),Z887,Z887⟩,⟨Z1928,Z5799,Z1928,Z1928⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z314 7),Z4634,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),Z5366,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2115 121),(R Z6789 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3018⟩,⟨⟨Z484,Z4866,Z484,Z484⟩,⟨(R u121 Z1268 121),Z5504,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2321 u13 13) u61 61),Z7158,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,Z3491⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5030,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u63 Z1566 63),(R (R Z5641 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z7771,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4275,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z956,Z5277,Z956,Z956⟩,⟨(R (R Z1975 u110 110) u118 118),Z5826,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2852⟩,⟨⟨(R u7 Z336 7),(R (R Z4738 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5387,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2171,Z6851,Z2171,Z2171⟩,(R u128 Z3103 128)⟩,⟨⟨Z522,Z4911,Z522,Z522⟩,⟨Z1313,Z5567,Z1313,Z1313⟩,⟨Z2402,Z7265,Z2402,Z2402⟩,Z3550⟩,⟨⟨(R u7 Z722 7),Z5071,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),Z5722,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2659,Z7824,Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨Z181,(R (R Z4425 u32 32) u96 96),Z181,Z181⟩,⟨(R u52 Z980 52),Z5300,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u71 Z2013 71),Z5854,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u52 Z2884 52)⟩,⟨⟨(R u71 Z369 71),Z4782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5408,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2223,Z6889,Z2223,Z2223⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R u28 Z558 28),Z4959,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),(R (R Z5604 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2452 u127 127),(R (R Z7497 u44 44) u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3611⟩,⟨⟨Z773,(R (R Z5124 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1813 u97 97) u100 100),Z5747,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u52 (R u36 Z2678 36) 52),Z3877⟩⟩,⟨⟨⟨Z286,(R (R Z4463 u32 32) u96 96),Z286,Z286⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5334,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z2059,Z6713,Z2059,Z2059⟩,(R u57 Z2941 57)⟩,⟨⟨Z456,(R (R Z4830 u32 32) u96 96),Z456,Z456⟩,⟨Z1212,(R (R Z5440 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2280,Z7038,Z2280,Z2280⟩,Z3415⟩,⟨⟨(R Z597 u92 92),Z5002,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5622 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2507,Z7615,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,(R Z2744 u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4139 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5260,Z938,Z938⟩,⟨Z1942,Z5807,Z1942,Z1942⟩,Z2825⟩,⟨⟨(R u71 Z319 71),Z4650,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z5371,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2128 121),(R (R Z6802 u44 44) u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z488,Z4880,Z488,Z488⟩,⟨(R u121 Z1276 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7167 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z669,Z5037,Z669,Z669⟩,⟨(R Z1600 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u52 Z2616 52),Z7779,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4290,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,Z5282,Z967,Z967⟩,⟨(R u7 Z1984 7),Z5835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2858⟩,⟨⟨(R u7 Z341 7),Z4747,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5392,Z1129,Z1129⟩,⟨(R Z2186 u122 122),(R Z6859 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z538,Z4927,Z538,Z538⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z5573,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2409 63),(R Z7283 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3570⟩,⟨⟨(R u71 Z736 71),Z5086,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z5729,Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z7834,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4442 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z984 28),Z5305,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2021 71),Z5860,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u52 Z2891 52)⟩,⟨⟨(R u1 Z389 1),Z4793,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5413,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,Z6894,Z2233,Z2233⟩,Z3335⟩,⟨⟨Z574,Z4973,Z574,Z574⟩,⟨(R Z1392 u92 92),(R (R Z5609 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2463,(R (R Z7535 u44 44) u82 82),Z2463,Z2463⟩,Z3644⟩,⟨⟨Z785,Z5150,Z785,Z785⟩,⟨(R u36 Z1819 36),Z5756,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 (R u36 Z2682 36) 52),Z3881⟩⟩,⟨⟨⟨Z290,Z4554,Z290,Z290⟩,⟨Z1044,(R (R Z5341 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2076,(R Z6744 u44 44),Z2076,Z2076⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z469,(R (R Z4834 u32 32) u96 96),Z469,Z469⟩,⟨Z1224,Z5458,Z1224,Z1224⟩,⟨(R Z2289 u100 100),Z7071,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3427⟩,⟨⟨(R u77 Z629 77),Z5010,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z5627 u32 32) u96 96),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨(R u121 Z2535 121),Z7655,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨(R u65 Z851 65),Z5218,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5777,Z1899,Z1899⟩,Z2761,(R (R Z3999 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4201 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5264,Z943,Z943⟩,⟨Z1950,Z5812,Z1950,Z1950⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z327 71),Z4679,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5377,Z1082,Z1082⟩,⟨Z2154,Z6813,Z2154,Z2154⟩,(R u121 Z3046 121)⟩,⟨⟨Z492,Z4890,Z492,Z492⟩,⟨Z1282,(R (R Z5518 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u62 Z2358 62),Z7197,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3519⟩,⟨⟨(R u77 Z680 77),Z5043,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5709,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2632,(R Z7793 u44 44),Z2632,Z2632⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5288,Z971,Z971⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z4755 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5397,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6866,Z2207,Z2207⟩,(R u63 Z3231 63)⟩,⟨⟨Z544,Z4944,Z544,Z544⟩,⟨(R u28 Z1349 28),Z5582,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2432,(R Z7457 u44 44),Z2432,Z2432⟩,Z3589⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5116 u32 32) u96 96),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R (R Z1760 u97 97) u100 100),Z5734,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R u52 Z2668 52),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4450 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5314 u32 32) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,Z2914⟩,⟨⟨(R u65 Z422 65),(R (R Z4800 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2239,Z6898,Z2239,Z2239⟩,Z3357⟩,⟨⟨Z581,(R (R Z4982 u32 32) u96 96),Z581,Z581⟩,⟨(R u28 Z1398 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2485,(R (R Z7561 u44 44) u82 82),Z2485,Z2485⟩,Z3651⟩,⟨⟨Z799,Z5185,Z799,Z799⟩,⟨(R u36 Z1825 36),Z5763,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u52 Z2688 52),Z3885⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4566,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1051,(R (R Z5345 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z2081 u100 100),Z6757,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z476,Z4852,Z476,Z476⟩,⟨(R Z1232 u96 96),Z5469,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2293 u100 100),Z7081,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3454⟩,⟨⟨(R u77 Z637 77),Z5016,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5632 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7704,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R Z859 u82 82),(R (R Z5236 u32 32) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5783,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2769 u118 118) u125 125),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4071 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5241 u32 32) u96 96),Z882,Z882⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z306 7),Z4594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R (R Z5350 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u57 Z2095 57),Z6785,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z481,Z4863,Z481,Z481⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u13 13) u61 61),(R Z7094 u82 82),(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,Z3472⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5026,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u62 Z1519 62),(R (R Z5638 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2585,Z7724,Z2585,Z2585⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4262 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z950,Z5273,Z950,Z950⟩,⟨(R (R Z1971 u110 110) u118 118),Z5821,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z332 71),Z4711,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1102,Z5383,Z1102,Z1102⟩,⟨(R Z2162 u44 44),(R Z6835 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u121 Z3060 121)⟩,⟨⟨Z517,Z4899,Z517,Z517⟩,⟨(R u28 Z1299 28),Z5547,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2367 62),(R Z7223 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3546⟩,⟨⟨(R u7 Z710 7),Z5052,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨Z2656,Z7809,Z2656,Z2656⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4342,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z977 52),Z5296,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u71 Z2007 71),Z5848,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2878⟩,⟨⟨(R u71 Z366 71),(R (R Z4771 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5404,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,Z6886,Z2217,Z2217⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z551,Z4949,Z551,Z551⟩,⟨Z1385,(R (R Z5601 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2449,(R Z7479 u44 44),Z2449,Z2449⟩,Z3606⟩,⟨⟨Z758,(R (R Z5121 u32 32) u96 96),Z758,Z758⟩,⟨(R u36 Z1773 36),Z5743,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 Z2675 52),Z3874⟩⟩,⟨⟨⟨Z269,(R (R Z4459 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R Z5327 u32 32) u96 96),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R u36 Z2047 36),(R Z6585 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z2937 57)⟩,⟨⟨Z440,(R (R Z4827 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1207 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2272,(R Z6988 u44 44),Z2272,Z2272⟩,Z3386⟩,⟨⟨Z594,(R (R Z4987 u32 32) u96 96),Z594,Z594⟩,⟨(R u28 Z1409 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2498,Z7605,Z2498,Z2498⟩,Z3677⟩,⟨⟨(R Z809 u96 96),Z5204,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5769,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R Z2740 u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,(R (R Z5245 u32 32) u96 96),Z888,Z888⟩,⟨Z1931,Z5800,Z1931,Z1931⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z315 7),Z4635,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u69 69),Z5367,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2119 121),Z6790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z485,Z4868,Z485,Z485⟩,⟨(R u121 Z1270 121),Z5506,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u77 Z2334 77),(R Z7163 u44 44),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3498⟩,⟨⟨Z652,Z5033,Z652,Z652⟩,⟨(R Z1574 u32 32),(R (R Z5643 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7772 u44 44),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5278,Z958,Z958⟩,⟨(R (R Z1976 u110 110) u118 118),Z5830,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2854⟩,⟨⟨(R u7 Z338 7),Z4743,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5388,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2177,(R Z6852 u44 44),Z2177,Z2177⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z525,Z4914,Z525,Z525⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5568,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7267,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R (R Z5075 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),Z5723,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2660 u116 116),Z7826,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3827⟩⟩,⟨⟨⟨Z184,(R (R Z4430 u32 32) u96 96),Z184,Z184⟩,⟨(R u28 Z981 28),Z5301,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u71 Z370 71),(R (R Z4786 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5409,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2224,Z6890,Z2224,Z2224⟩,Z3318⟩,⟨⟨(R u28 Z560 28),(R (R Z4966 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),(R (R Z5605 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2453 u127 127),(R (R Z7508 u44 44) u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3613⟩,⟨⟨(R Z779 u32 32),(R (R Z5125 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5748,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u52 Z2679 52),Z3878⟩⟩,⟨⟨⟨Z287,Z4522,Z287,Z287⟩,⟨Z1023,Z5336,Z1023,Z1023⟩,⟨Z2070,Z6731,Z2070,Z2070⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,(R (R Z4831 u32 32) u96 96),Z459,Z459⟩,⟨Z1215,(R (R Z5441 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2281,Z7044,Z2281,Z2281⟩,Z3422⟩,⟨⟨(R Z598 u92 92),Z5005,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5623 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u57 Z2509 57),(R Z7623 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5774,Z1894,Z1894⟩,(R Z2745 u61 61),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4150,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5261,Z940,Z940⟩,⟨Z1945,Z5808,Z1945,Z1945⟩,Z2826⟩,⟨⟨(R u71 Z320 71),Z4658,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R Z2131 u97 97),Z6807,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u57 Z3032 57)⟩,⟨⟨Z489,Z4886,Z489,Z489⟩,⟨(R u121 Z1277 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z7171,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505⟩,⟨⟨(R Z675 u13 13),Z5038,(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5648 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u52 Z2619 52),(R Z7787 u44 44),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3780⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4298,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z968,Z5283,Z968,Z968⟩,⟨(R u7 Z1986 7),Z5838,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2863⟩,⟨⟨(R u7 Z342 7),Z4748,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5393,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6862,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨Z540,Z4935,Z540,Z540⟩,⟨Z1341,Z5574,Z1341,Z1341⟩,⟨(R u63 Z2413 63),(R Z7408 u82 82),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3583⟩,⟨⟨(R u71 Z739 71),(R (R Z5089 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z5730,Z1757,Z1757⟩,⟨(R Z2664 u116 116),(R Z7843 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4445 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5307,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u71 Z2022 71),Z5863,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u65 Z415 65),Z4794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5415,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,Z3351⟩,⟨⟨Z576,Z4975,Z576,Z576⟩,⟨Z1393,(R (R Z5610 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7541 u82 82),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z788,Z5178,Z788,Z788⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5758,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 (R u36 Z2683 36) 52),Z3882⟩⟩,⟨⟨⟨Z291,Z4559,Z291,Z291⟩,⟨Z1046,(R (R Z5342 u32 32) u96 96),Z1046,Z1046⟩,⟨(R Z2077 u100 100),Z6749,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z470,(R (R Z4835 u32 32) u96 96),Z470,Z470⟩,⟨Z1227,Z5460,Z1227,Z1227⟩,⟨(R Z2290 u100 100),Z7073,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3428⟩,⟨⟨(R u77 Z631 77),Z5013,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R (R Z1472 u13 13) u61 61),(R (R Z5628 u32 32) u96 96),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨(R u121 Z2538 121),(R Z7656 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨(R u65 Z853 65),Z5220,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,Z5779,Z1900,Z1900⟩,Z2764,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4202 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z944,Z5265,Z944,Z944⟩,⟨Z1951,Z5814,Z1951,Z1951⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z328 71),Z4681,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5378,Z1088,Z1088⟩,⟨(R Z2157 u44 44),(R Z6814 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u121 Z3047 121)⟩,⟨⟨Z493,Z4891,Z493,Z493⟩,⟨Z1288,(R (R Z5519 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u62 Z2360 62),(R Z7198 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3521⟩,⟨⟨(R u77 Z683 77),Z5044,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R Z1605 u127 127),Z5710,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2639,Z7795,Z2639,Z2639⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),Z5289,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1993 7),Z5843,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2874⟩,⟨⟨(R u71 Z362 71),Z4762,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R Z6874 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z545,Z4945,Z545,Z545⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨Z2434,Z7461,Z2434,Z2434⟩,Z3591⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5117 u32 32) u96 96),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5735,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u52 (R u36 Z2669 36) 52),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4451 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5320,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z2035 36),Z6329,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4807,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1182,(R (R Z5433 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,Z3372⟩,⟨⟨Z583,(R (R Z4983 u32 32) u96 96),Z583,Z583⟩,⟨(R u28 Z1402 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2487,(R (R Z7563 u44 44) u82 82),Z2487,Z2487⟩,Z3663⟩,⟨⟨(R Z805 u96 96),Z5190,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5764,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2719,Z3886⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4567,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1053,(R (R Z5346 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z2082 u100 100),Z6759,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z477,Z4853,Z477,Z477⟩,⟨(R Z1233 u96 96),Z5475,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2294 u100 100),(R Z7087 u82 82),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3455⟩,⟨⟨(R u77 Z638 77),Z5017,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u62 Z1507 62),(R (R Z5633 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2551 121),Z7705,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨Z873,(R (R Z5237 u32 32) u96 96),Z873,Z873⟩,⟨(R (R Z1920 u69 69) u97 97),Z5784,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z2770 u118 118) u125 125),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z5242 u32 32) u96 96),Z884,Z884⟩,⟨Z1925,Z5794,Z1925,Z1925⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z308 7),Z4602,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1064,Z5363,Z1064,Z1064⟩,⟨(R u57 Z2099 57),Z6786,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z482,Z4864,Z482,Z482⟩,⟨(R u57 Z1248 57),Z5501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u13 13) u61 61),Z7147,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,Z3473⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5027,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u62 Z1520 62),(R (R Z5639 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7729 u44 44),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4263 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z952,Z5274,Z952,Z952⟩,⟨(R Z1973 u118 118),Z5824,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4715,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,Z5384,Z1105,Z1105⟩,⟨Z2164,Z6848,Z2164,Z2164⟩,(R Z3069 u127 127)⟩,⟨⟨Z518,Z4901,Z518,Z518⟩,⟨(R u28 Z1300 28),Z5557,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2368 62),(R Z7261 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3547⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1714 36),Z5715,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2657,(R Z7812 u44 44),Z2657,Z2657⟩,Z3809⟩⟩,⟨⟨⟨Z162,Z4350,Z162,Z162⟩,⟨(R u28 Z978 28),Z5298,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2010 71),Z5850,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u52 Z2879 52)⟩,⟨⟨(R u71 Z367 71),Z4774,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,(R Z6887 u82 82),Z2220,Z2220⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u28 Z552 28),Z4950,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1386,(R (R Z5602 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2450 u127 127),(R Z7490 u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3609⟩,⟨⟨Z762,(R (R Z5122 u32 32) u96 96),Z762,Z762⟩,⟨Z1791,Z5744,Z1791,Z1791⟩,(R u52 (R u36 Z2676 36) 52),Z3875⟩⟩,⟨⟨⟨Z270,(R (R Z4461 u32 32) u96 96),Z270,Z270⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5330,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u36 Z2048 36),Z6677,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z2939 57)⟩,⟨⟨Z452,(R (R Z4828 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1208 u32 32),(R (R Z5438 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2275,Z7004,Z2275,Z2275⟩,Z3388⟩,⟨⟨(R Z595 u92 92),(R (R Z4988 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1410 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u128 Z2499 128),Z7607,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3707⟩,⟨⟨(R Z810 u96 96),Z5206,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z5770,Z1871,Z1871⟩,(R Z2741 u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4137 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5258,Z917,Z917⟩,⟨Z1937,Z5803,Z1937,Z1937⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z316 7),Z4638,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u69 69),Z5369,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2121 121),(R Z6793 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z486,Z4869,Z486,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u77 Z2336 77),Z7164,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3500⟩,⟨⟨Z663,Z5034,Z663,Z663⟩,⟨Z1590,(R (R Z5644 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z7777,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4286,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,Z5279,Z964,Z964⟩,⟨Z1977,Z5832,Z1977,Z1977⟩,Z2855⟩,⟨⟨(R u7 Z339 7),Z4745,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5390,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6856,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u62 Z3189 62)⟩,⟨⟨Z529,Z4921,Z529,Z529⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5569,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2406,Z7273,Z2406,Z2406⟩,Z3566⟩,⟨⟨(R u7 Z725 7),Z5078,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5725,Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R Z7827 u44 44),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨Z188,(R (R Z4431 u32 32) u96 96),Z188,Z188⟩,⟨Z982,Z5303,Z982,Z982⟩,⟨(R u71 Z2018 71),Z5857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2888⟩,⟨⟨Z386,Z4789,Z386,Z386⟩,⟨(R u71 Z1165 71),Z5410,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,Z6892,Z2226,Z2226⟩,Z3322⟩,⟨⟨(R u28 Z563 28),Z4969,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1390 u92 92),(R (R Z5606 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,(R (R Z7518 u44 44) u82 82),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R Z782 u32 32),Z5141,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5750,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u52 (R u36 Z2680 36) 52),Z3879⟩⟩,⟨⟨⟨Z288,Z4541,Z288,Z288⟩,⟨Z1027,Z5337,Z1027,Z1027⟩,⟨Z2071,Z6733,Z2071,Z2071⟩,(R u57 Z2946 57)⟩,⟨⟨Z462,(R (R Z4832 u32 32) u96 96),Z462,Z462⟩,⟨Z1220,Z5454,Z1220,Z1220⟩,⟨Z2284,(R Z7049 u44 44),Z2284,Z2284⟩,Z3424⟩,⟨⟨(R u77 Z626 77),Z5008,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1447,(R (R Z5625 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R Z7629 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u1 Z823 1),Z5214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5775,Z1895,Z1895⟩,Z2757,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4177,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5262,Z941,Z941⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨Z490,Z4887,Z490,Z490⟩,⟨(R u121 Z1279 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),Z7193,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨(R Z677 u13 13),Z5039,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5650 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u52 Z2620 52),Z7790,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4299,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5286,Z969,Z969⟩,⟨(R u7 Z1987 7),Z5839,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2864⟩,⟨⟨(R u7 Z343 7),Z4749,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6864,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z541,(R (R Z4939 u32 32) u96 96),Z541,Z541⟩,⟨(R u28 Z1346 28),Z5579,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2415 63),(R Z7440 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3585⟩,⟨⟨(R u71 Z740 71),Z5100,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z5732,Z1758,Z1758⟩,⟨Z2665,(R Z7845 u44 44),Z2665,Z2665⟩,Z3837⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4446 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z987 28),Z5308,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),Z5864,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4796,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u71 Z1172 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2237,Z6896,Z2237,Z2237⟩,Z3353⟩,⟨⟨Z577,(R (R Z4980 u32 32) u96 96),Z577,Z577⟩,⟨(R u28 Z1396 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7549 u82 82),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3647⟩,⟨⟨Z795,Z5180,Z795,Z795⟩,⟨(R u36 Z1822 36),Z5761,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 (R u36 Z2685 36) 52),Z3883⟩⟩,⟨⟨⟨Z292,Z4562,Z292,Z292⟩,⟨Z1049,(R (R Z5343 u32 32) u96 96),Z1049,Z1049⟩,⟨(R Z2078 u100 100),Z6755,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z472,(R (R Z4836 u32 32) u96 96),Z472,Z472⟩,⟨(R Z1229 u96 96),Z5465,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2291,Z7077,Z2291,Z2291⟩,Z3430⟩,⟨⟨(R u77 Z632 77),Z5014,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u77 Z1487 77),(R (R Z5629 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2542 121),Z7659,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩,⟨⟨(R u65 Z854 65),(R (R Z5222 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z5780,Z1905,Z1905⟩,(R (R Z2766 u118 118) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4210,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z945,Z5266,Z945,Z945⟩,⟨Z1954,Z5817,Z1954,Z1954⟩,Z2837⟩,⟨⟨(R u71 Z329 71),Z4682,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1090,Z5379,Z1090,Z1090⟩,⟨(R Z2159 u44 44),Z6831,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u121 Z3048 121)⟩,⟨⟨Z503,Z4892,Z503,Z503⟩,⟨(R u28 Z1289 28),Z5540,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u62 Z2362 62),Z7199,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3531⟩,⟨⟨Z689,Z5047,Z689,Z689⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z7798,Z2651,Z2651⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4318 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5290,Z973,Z973⟩,⟨(R u7 Z1995 7),Z5844,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4763,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5399,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),Z6875,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z546,Z4946,Z546,Z546⟩,⟨Z1378,(R (R Z5598 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2438,Z7463,Z2438,Z2438⟩,Z3594⟩,⟨⟨(R u71 Z748 71),(R (R Z5118 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5736,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u52 Z2670 52),Z3866⟩⟩,⟨⟨⟨Z247,(R (R Z4454 u32 32) u96 96),Z247,Z247⟩,⟨Z1002,Z5321,Z1002,Z1002⟩,⟨(R u36 Z2041 36),(R Z6333 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u65 Z428 65),Z4811,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R (R Z5434 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2241,(R (R Z6955 u44 44) u82 82),Z2241,Z2241⟩,Z3375⟩,⟨⟨Z587,(R (R Z4984 u32 32) u96 96),Z587,Z587⟩,⟨(R u28 Z1403 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u128 Z2488 128),(R Z7584 u44 44),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3670⟩,⟨⟨Z806,(R (R Z5195 u32 32) u96 96),Z806,Z806⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5765,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2720,Z3899⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4574,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1054,(R (R Z5347 u32 32) u96 96),Z1054,Z1054⟩,⟨Z2083,(R Z6760 u44 44),Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨Z478,Z4856,Z478,Z478⟩,⟨(R Z1234 u96 96),Z5479,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2295,(R Z7088 u82 82),Z2295,Z2295⟩,Z3456⟩,⟨⟨(R u77 Z641 77),Z5018,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u62 Z1509 62),(R (R Z5634 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2556 u97 97),Z7707,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3738⟩,⟨⟨Z875,(R (R Z5238 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1921 u69 69),Z5786,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 Z2774 62),Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31787 ok31787)
