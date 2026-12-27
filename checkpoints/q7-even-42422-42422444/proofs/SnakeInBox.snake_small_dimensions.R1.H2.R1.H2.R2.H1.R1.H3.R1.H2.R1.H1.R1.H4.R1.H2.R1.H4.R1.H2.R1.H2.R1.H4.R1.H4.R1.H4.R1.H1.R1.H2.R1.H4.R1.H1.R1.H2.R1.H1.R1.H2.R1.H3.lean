import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38271 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326223) (lf 90117) (lf 90117)) (node (lf 85837127663781805736280076) (lf 8855139800492854706200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503843527) (lf 7896161325630509187124) (lf 15503843527) (lf 15503843527)) (node (lf 53332555735073) (lf 936831191234117654) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 9150620972045170425880) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 131407277777095) (lf 936842186350477344) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 8781587035567761784900) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429659287) (lf 13691314252) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 126459138850916) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043033) (lf 972854491231813644) (lf 136903762043033) (lf 136903762043033)) (lf 974951))) (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 7527046284777389129752) (lf 6375596059) (lf 6375596059)) (node (lf 15638143173) (lf 8486511179185817124916) (lf 15638143173) (lf 15638143173)) (node (lf 6913024067) (lf 7674755344256643710998) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 8855419057754612645974) (lf 16040714443) (lf 16040714443)) (node (lf 9076870068535266164902) (lf 999917870841004064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 102266661453876) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 936823494652723208) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 8781650087062056714310) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619751945) (lf 16107044871) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248542897) (lf 7822257251347178405932) (lf 17248542897) (lf 17248542897)) (node (lf 122610245066955) (lf 8781623033578455236620) (lf 122610245066955) (lf 122610245066955)) (lf 1153058410315284696))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 10625756950164884619280) (lf 8855247886883911794712) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175256455500821782538) (lf 8486484160886587736122) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 59930430971973) (lf 972862187813208090) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 385041) (lf 3391835) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 8855247889082935050268) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948559) (lf 8855464095949909688410) (lf 16174948559) (lf 16174948559)) (node (lf 16712081641) (lf 7674737340853250474026) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321931657363) (lf 10201686040) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819259559) (lf 126456320278586) (lf 12819259559) (lf 12819259559)) (node (lf 118211661586583) (lf 5682263784414951669772) (lf 118211661586583) (lf 118211661586583)) (lf 9445818464107209818288)) (node (node (lf 972861642219094152) (lf 963869285632622644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 8412670155297269645356) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 747678904554356756) (lf 6241820749) (lf 6241820749)) (lf 17249018097))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 8855392002071987912728) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074085041039229092) (lf 7674728324857902694426) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 8043735265026314502172) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1103509461450686476) (lf 5704933395) (lf 5704933395)) (node (lf 7315693645) (lf 7969930285327948841008) (lf 7315693645) (lf 7315693645))) (node (node (lf 6641530511650192507012) (lf 774704900767711243) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 20938948632) (lf 131955623329876) (lf 20938948632) (lf 20938948632)) (node (lf 53332287348761) (lf 6493929530858903093260) (lf 53332287348761) (lf 53332287348761)) (lf 1859795)) (node (node (lf 120407194820755) (lf 1117015861950873696) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369543813) (lf 7527109350565335220276) (lf 15369543813) (lf 15369543813)) (node (lf 123710025195679) (lf 8191246162823429537812) (lf 123710025195679) (lf 123710025195679)) (lf 3178761)))) (node (node (node (node (lf 286727) (lf 3227927) (lf 286727) (lf 286727)) (node (lf 86321998758028) (lf 102264782405656) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564253893) (lf 8486457135990288580660) (lf 14564253893) (lf 14564253893)) (node (lf 12986944728738600452128) (lf 1071939182068498454) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 1324114368627269638) (lf 102265050841116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (node (lf 128108608413863) (lf 1071953475719790624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 3424627) (lf 11879456905) (lf 11879456905)) (node (lf 1369155862660497424) (lf 9150666010240467468316) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 102762974708232082422267924) (lf 6051207670890045292552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194319) (lf 7674755370644922777670) (lf 16175194319) (lf 16175194319))) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 136354877866086) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 8560027917512914272268) (lf 16711885013) (lf 16711885013)) (lf 16712130775))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 8264916047727113371672) (lf 10671579287) (lf 10671579287)) (node (lf 14564335753) (lf 9150611980239078457396) (lf 14564335753) (lf 14564335753)) (node (lf 15369789635) (lf 8191291199919214952470) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452195) (lf 8264916049926136627228) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 8855446079352376918102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500755045) (lf 1071978764487606304) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 119858847760436) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1071931485487104008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 8781587038866296668234) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 16643981319) (lf 5972893717) (lf 5972893717)) (node (lf 2097328) (lf 8855274919476792344620) (lf 2097328) (lf 2097328)) (node (lf 122060489244874) (lf 6493929535256949604372) (lf 122060489244874) (lf 122060489244874)) (lf 892989))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 7896044216647034552344) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8855464078357723643962) (lf 120410282221763) (lf 120410282221763)) (node (lf 107598678076773038304280644) (lf 8191093043734633545754) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 8264979100320919928860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 9150612004428334268512) (lf 14027432081) (lf 14027432081)) (node (lf 16040878251) (lf 7969930282029413957674) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108525670547) (lf 954846693215076376) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577454247) (lf 117661435084876) (lf 16577454247) (lf 16577454247)) (node (lf 135804116066455) (lf 6272559594774731063308) (lf 135804116066455) (lf 135804116066455)) (lf 974931)) (node (node (lf 32437673631771) (lf 954865384644313146) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042086981) (lf 8855401020266358947884) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 972858889278324756) (lf 53332690034775) (lf 53332690034775)) (lf 2105585))) (node (node (node (lf 319495) (lf 3211577) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8412679151501408124952) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 8412724216084984234060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 8560181047596826542106) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3178857) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1103509466550960216) (lf 14698586323) (lf 14698586323)) (node (lf 1941733) (lf 8191327243009885143088) (lf 1941733) (lf 1941733))) (node (node (lf 7822230220957683957892) (lf 954848891969896476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 8559964867118130970636) (lf 66526426865689) (lf 66526426865689)) (lf 991349)) (node (node (lf 8043618172539944263818) (lf 1117018059967332363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182341) (lf 8264979113515059462196) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099679) (lf 8560226080294565445652) (lf 122610245099679) (lf 122610245099679)) (lf 3293449)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 10537304204) (lf 119856968712216) (lf 10537304204) (lf 10537304204)) (node (lf 15638077639) (lf 8265105214304626065460) (lf 15638077639) (lf 15638077639)) (node (lf 123709958062288) (lf 7453277321781414592534) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155211) (lf 3342663) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 119857237147676) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 135805726941383) (lf 1044943972181000224) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 116559775957036) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 7674521149379438624776) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16040911055) (lf 8781560015069509140550) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 15033524320) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 7822230229749414133804) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 7674638245168773726220) (lf 16711884953) (lf 16711884953)) (lf 2023639))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 6862999526919656341528) (lf 14966579351) (lf 14966579351)) (node (lf 972891882010476680) (lf 8855355991966666555450) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007331) (lf 8560289131788860375062) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 6862999529118679597084) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 9150611998930776129622) (lf 62127843418129) (lf 62127843418129)) (node (lf 1621361844068098150) (lf 8191237165519779430438) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074901) (lf 131953475846196) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748167) (lf 7674728314962298044424) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 8560262142076933308496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893705) (lf 810742494416699399) (lf 5972893705) (lf 5972893705)) (node (lf 5033746499) (lf 8043699245025388494892) (lf 5033746499) (lf 5033746499)) (node (lf 999919527894007962) (lf 6051225691885624573972) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105581))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 8412634115505134338072) (lf 15235063971) (lf 15235063971)) (node (lf 13893198019) (lf 8412670172889455689804) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076773038304034852) (lf 8191120065332397817882) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 9150422815860589019164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206673) (lf 8855473108646722584676) (lf 15101206673) (lf 15101206673)) (node (lf 130857723248810) (lf 8191237171017337569328) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 117108525703317) (lf 1008889885857349639) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252682358950) (lf 126457528238156) (lf 135252682358950) (lf 135252682358950)) (node (lf 9076770979996205891734) (lf 7305577262904345001996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13651122103079349665842)) (node (node (lf 85232590831888008332066826) (lf 1008922873824018516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 9150566939844758159404) (lf 15369543875) (lf 15369543875)) (node (lf 53332690001951) (lf 6272631656766815633428) (lf 53332690001951) (lf 53332690001951)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 9150566928849641881624) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 8855464088253328293964) (lf 112713566560397) (lf 112713566560397)) (node (lf 61029942616103) (lf 8781587012478017601562) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 3244399) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8265123215508996046876) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 630578716770140168) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 8560181067388035842110) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256524826167014998022) (lf 1035913685262712860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584834534455804051482) (lf 123159932829786) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509781) (lf 7305604284502109274124) (lf 123709622509781) (lf 123709622509781)) (lf 2040053)) (node (node (lf 18143888236565) (lf 6862891440528599253016) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 9150422829054728552500) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1008928926708908190) (lf 6493947550754970746902) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 131951596797976) (lf 4228128799) (lf 4228128799)) (node (lf 15637995657) (lf 9150548929844295155764) (lf 15637995657) (lf 15637995657)) (node (lf 1859683) (lf 7453367393773962166294) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 131951865233436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 9150621005030519259220) (lf 14966989007) (lf 14966989007)) (node (lf 9076870068535266394310) (lf 972891874627551264) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (node (lf 1482931) (lf 125355869110316) (lf 1482931) (lf 1482931)) (node (lf 1098997070629994644) (lf 8781325793804024987656) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 62129856946281) (lf 8781587036667273412678) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48930482233367) (lf 15301959780) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325087) (lf 8412526040109193527340) (lf 12819325087) (lf 12819325087)) (node (lf 12765570287955625001034) (lf 8781541968785162420236) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 8121032793))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 8043591147639215128600) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766004360) (lf 8855392020763685584954) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 59930430972003) (lf 792718200034033690) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 8043591149838238384156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078771728) (lf 8412724223781565628506) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175145191) (lf 8560289140584953397286) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 702645114081869848) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751396) (lf 117660227125306) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 8191291192222633558024) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419117745) (lf 8560289168072744091736) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307280490633) (lf 918828891312324652) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 6241869853) (lf 7969687075554907602964) (lf 6241869853) (lf 6241869853)) (lf 210014640652382))) (node (node (node (lf 11074117765) (lf 3326257) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 8043735262827291246616) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8412679180088710447180) (lf 1679437) (lf 1679437)) (node (lf 130307766132901) (lf 7674638252865355120666) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302667) (lf 3375461) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8486421093999130017820) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103509461182251016) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 8560181059691454447664) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 1080947482513244184) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989973884518550) (lf 119860995244116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348821) (lf 8191020978444014092300) (lf 53332287348821) (lf 53332287348821)) (lf 2007219)) (node (node (lf 120407194837147) (lf 1008923970718318603) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609413) (lf 8855464070661142249516) (lf 15369609413) (lf 15369609413)) (node (lf 6376087631) (lf 7969732111551181389844) (lf 6376087631) (lf 6376087631)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3244351) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 9150666036628746534988) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 108203214782563847118798886) (lf 8560289133987883630618) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473609) (lf 3375473) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8412724189696705167388) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 8190984947447971807240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906480301) (lf 7674737355146901635140) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777031044682629126) (lf 12080701492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 125359358771296) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 738667307118886924) (lf 15101272279) (lf 15101272279)) (lf 2023543)) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893165251) (lf 8265060178308352278580) (lf 13893165251) (lf 13893165251)) (node (lf 53332690051153) (lf 8781343815899115896854) (lf 53332690051153) (lf 53332690051153)) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 85837127663780156267462668) (lf 9150287705672744402968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503909063) (lf 8043735278220454035508) (lf 15503909063) (lf 15503909063)) (node (lf 53332287299617) (lf 972859988789952534) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (node (lf 1324083581831888902) (lf 9150666008041444212760) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5436465223) (lf 8265123246295321624660) (lf 5436465223) (lf 5436465223)) (node (lf 131407277777063) (lf 891809487940616224) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731940489) (lf 3506545) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 9150611967044938924060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51132995510293) (lf 7674512142180183867400) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 8191327254005001420868) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671546515) (lf 13691347020) (lf 10671546515) (lf 10671546515)) (node (lf 4094124077) (lf 131956697071716) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 999876089398689804) (lf 15101272277) (lf 15101272277)) (lf 974935))) (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 7822194189957278826520) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 8855446060660679245876) (lf 14564237449) (lf 14564237449)) (node (lf 6913024035) (lf 7969903249436533407766) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017453136398098442) (lf 3244369) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 7822194192156302082076) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 9150566962934502342742) (lf 14966972615) (lf 14966972615)) (node (lf 9076870067985174806694) (lf 1044953867785797664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 972852292208558088) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722695761) (lf 8781695123058330501190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797333) (lf 16107233392) (lf 2214797333) (lf 2214797333)) (node (lf 1556656) (lf 8264979109117012951084) (lf 1556656) (lf 1556656)) (node (lf 122610245066907) (lf 8560289126291302236172) (lf 122610245066907) (lf 122610245066907)) (lf 1121531563521933528))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 8486511182484352008250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 59930430971941) (lf 999883785980084250) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 647185) (lf 3440987) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 9150395794262824747036) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 9150666044325327929434) (lf 132506252353743) (lf 132506252353743)) (node (lf 1117024664621465828) (lf 7969885246033140170794) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516071190675) (lf 810731505138958360) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819259543) (lf 131953878499386) (lf 12819259543) (lf 12819259543)) (node (lf 135804653068487) (lf 666609712812425228) (lf 135804653068487) (lf 135804653068487)) (lf 9445818464106941382832)) (node (node (lf 118757524684936) (lf 981883684142137396) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 891794094777696276) (lf 6241820701) (lf 6241820701)) (lf 17249018081))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 9150539907251877609496) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 8486484170782192386124) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003056068993060733092) (lf 8781532969282489057306) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 8265096193911231774748) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1103509461987557396) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 8191291214212866113584) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822122132367603810436) (lf 774704907143184412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 7231799293808627335180) (lf 66526426882073) (lf 66526426882073)) (lf 1859763)) (node (node (lf 120409073868947) (lf 1080989262411497479) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 7822257255745224917044) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162959) (lf 8560181044298291658772) (lf 123710025162959) (lf 123710025162959)) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 10537353364) (lf 112160387203096) (lf 10537353364) (lf 10537353364)) (node (lf 15637995717) (lf 8855392017465150701620) (lf 15637995717) (lf 15637995717)) (node (lf 12986944727638820388896) (lf 7231862349700968775702) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 112160655638556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 8486511196778003169364) (lf 6375989323) (lf 6375989323)) (node (lf 131407143526599) (lf 936853181466918944) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940553) (lf 3506547) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 7010438362724686807048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194287) (lf 7969903275824812474438) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 14362435670) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 136355548954736) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 7305676342096147333132) (lf 14564368537) (lf 14564368537)) (lf 2040055))) (node (node (node (lf 1204363) (lf 3244321) (lf 1204363) (lf 1204363)) (node (lf 12819095707) (lf 8412490000317058220056) (lf 12819095707) (lf 12819095707)) (node (lf 15638077577) (lf 9150620987438333214772) (lf 15638077577) (lf 15638077577)) (node (lf 15369789603) (lf 8560226081394077073430) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 8412490002516081475612) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 66528037642343) (lf 1071984262045827104) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7231862342004387381256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312604388730732592) (lf 8560262138778398425162) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797321) (lf 16644104312) (lf 2214797321) (lf 2214797321)) (node (lf 1597507) (lf 9150422824656682041388) (lf 1597507) (lf 1597507)) (node (lf 122060489244826) (lf 7674521155976508391444) (lf 122060489244826) (lf 122060489244826)) (lf 761917))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 8264979098121896673304) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 9150666026733141884986) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 7305676349792728727578) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 8412553052910864777244) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 8855473106447699329120) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040681643) (lf 8560226092389193351210) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283283) (lf 963853892201398296) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577454231) (lf 119860458373196) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061571270) (lf 6493920523659648335884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 811091)) (node (node (lf 50031738724379) (lf 963872583899070522) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940561512599404548) (lf 9150548925446248644652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338139) (lf 1044916484389994516) (lf 6510338139) (lf 6510338139)) (lf 2105569))) (node (node (node (lf 581639) (lf 3227961) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 8855401009271242670104) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947084) (lf 8486511192379956658252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61029942616163) (lf 8781541976481743814682) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7600842271574581133446) (lf 3228009) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 9150539909450900865052) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 5460866824533992112136) (lf 14295916739) (lf 14295916739)) (node (lf 1941709) (lf 8560262124484747264048) (lf 1941709) (lf 1941709))) (node (node (lf 7822230220957885309060) (lf 954848892238331932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064422427) (lf 126458199326806) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769369) (lf 6051225687487578062860) (lf 66526963769369) (lf 66526963769369)) (lf 958565)) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412670172895966150788) (lf 8412553066105004310580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708973774) (lf 8191327227616722354196) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326217)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 8412679166894570913844) (lf 14027382921) (lf 14027382921)) (node (lf 140752589668568) (lf 8191147084731138834454) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1269899) (lf 3162443) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8855464092651374805076) (lf 7449862223) (lf 7449862223)) (node (lf 135805726941351) (lf 1071965570347876384) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 117659287601196) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109332) (lf 7969669054559328321544) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16040911023) (lf 7969930297422576746566) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 15301640199) (lf 48929945346069) (lf 48929945346069)) (node (lf 1432179320012783646) (lf 7896017206044386557996) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9150593986187843240088) (lf 7453376395475658784780) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2039929))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 7527082313574408159256) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476048404616) (lf 9150503897146556252218) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1859779) (lf 8781695096670051434518) (lf 1859779) (lf 1859779))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 7527082315773431414812) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 8855473100950141190230) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789404901) (lf 8191291208715307974694) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 136351522422836) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 8191237149027105013768) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 8781623070961850581072) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84122774184073) (lf 810742494416699403) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 6510321755) (lf 6125012668180596998164) (lf 6510321755) (lf 6510321755)) (lf 2007277))) (node (node (node (lf 11074084997) (lf 3244337) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 8855355973274968883224) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 8486457149184428113996) (lf 14698537163) (lf 14698537163)) (node (lf 128108474425541) (lf 8560054946807259938842) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 7822338307344378200092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948497) (lf 9150621013826612281444) (lf 16174948497) (lf 16174948497)) (node (lf 130857723052202) (lf 7674737344151785357360) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 99516071190661) (lf 1008889885857349643) (lf 99516071190661) (lf 99516071190661)) (node (lf 135252682358934) (lf 131955086458956) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076798002144061472918) (lf 7453151215494289850380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023669)) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 8412724198492798189612) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338127) (lf 6493992585651732906004) (lf 6510338127) (lf 6510338127)) (lf 3252619))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 8412724187497681911832) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886822541) (lf 9150611993433217990732) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731273252903) (lf 8191327230915257237530) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (node (lf 16175177901) (lf 8560226103384309628990) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 1116978478555529244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584825526706189451290) (lf 125358956118106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564384981) (lf 7674539165976971395084) (lf 14564384981) (lf 14564384981)) (lf 2007269)) (node (node (lf 18143888236557) (lf 7526974227183351070744) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504384708614) (lf 7822338320538517733428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1008928926440472734) (lf 7010456384819777716246) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260685)))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (node (lf 14564335813) (lf 8265123228703135580212) (lf 14564335813) (lf 14564335813)) (node (lf 6913040483) (lf 7674728322658879438870) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520702001000833034) (lf 136349911810076) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040730831) (lf 9150666041026793046100) (lf 16040730831) (lf 16040730831)) (node (lf 9076870068535266394278) (lf 999913472794427424) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 126455380754476) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 693629111553441800) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 8191327255104513048646) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910025) (lf 15436144742) (lf 1677910025) (lf 1677910025)) (node (lf 1564847) (lf 8855247897879028072492) (lf 1564847) (lf 1564847)) (node (lf 12765570287955625000986) (lf 8560226075896518934540) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 13872496543863466164312))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 53328528777233) (lf 8264952076524132401176) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 57731139264581) (lf 855768595756744730) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7527046286980976582794) (lf 3490135) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307602444) (lf 8264952078723155656732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078755344) (lf 8486511200076538052698) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712016103) (lf 7305703380186586021930) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 10200743943) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 119859250413626) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 8191327221019652587528) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107210014928) (lf 8781650096957661364312) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84122707067016) (lf 837768496066019380) (lf 84122707067016) (lf 84122707067016)) (node (lf 13624729795) (lf 7896161321232462676012) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 8191048004439824875540) (lf 6510321749) (lf 6510321749)) (lf 210014640652350))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 8265096191712208519192) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 8855401037858544992332) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474179749) (lf 7969786158045244817434) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433739) (lf 3391845) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8855355975473992138780) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 666609718516678668) (lf 5839167571) (lf 5839167571)) (node (lf 7584194661) (lf 8781541988576371720240) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108525670533) (lf 1116976279532273688) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120606745) (lf 123159530176596) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882133) (lf 8559955859918876213260) (lf 66526426882133) (lf 66526426882133)) (lf 2023651)) (node (node (lf 102814874558611) (lf 1117010363385823239) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931077) (lf 9150611975841031946284) (lf 13758931077) (lf 13758931077)) (node (lf 105784551419033653416149022) (lf 8781388850795878055956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 3277119) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1026919682161262724) (lf 8486529178191163850776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 8265105231896812109908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407277777123) (lf 882795691481792544) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5435957257) (lf 3408241) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 8486511165991677591580) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 8191246189211708604484) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 12080734260) (lf 10268893331) (lf 10268893331)) (node (lf 104466155454618) (lf 126458870415456) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622509721) (lf 747674506507845644) (lf 123709622509721) (lf 123709622509721)) (lf 991351)) (node (node (lf 18143888187405) (lf 8264843990133075312664) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430036163) (lf 8412634130898297126964) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018385) (lf 792716001010778134) (lf 53332690018385) (lf 53332690018385)) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 85837127663781805736230924) (lf 94568200896536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 8265096207105371308084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738600517712) (lf 999881586956828694) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 684626317392527492) (lf 3195205) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 94568469331996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 8412697198885266473044) (lf 6376005711) (lf 6376005711)) (node (lf 135805324288199) (lf 936845484885409824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8855473069064303984668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632900) (lf 7969660047360073564168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143398363182) (lf 8781623064364780814404) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429642899) (lf 14228185172) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 136354743648356) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 1044912086343483404) (lf 136904298930389) (lf 136904298930389)) (lf 7986798679))) (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 7895981166252251250712) (lf 6375596055) (lf 6375596055)) (node (lf 15637979273) (lf 9150593965840568942644) (lf 15637979273) (lf 15637979273)) (node (lf 15504023779) (lf 8560199059796312801302) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3260753) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 7895981168451274506268) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 8412724221582542372950) (lf 16040714439) (lf 16040714439)) (node (lf 1908841) (lf 1071975465952673824) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 116560312827956) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 999873890375434248) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 8191291228506517274698) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233365) (lf 16107044875) (lf 48930482233365) (lf 48930482233365)) (node (lf 17181425840) (lf 8412553061706957799468) (lf 17181425840) (lf 17181425840)) (node (lf 122610245001371) (lf 675621310113693716) (lf 122610245001371) (lf 122610245001371)) (lf 1153058410180968664))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 7527109335172172431384) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 8855446063959214129210) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731139018789) (lf 1044919782924877850) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 3490139) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 7527109337371195686940) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206733) (lf 8486529217773582450784) (lf 15101206733) (lf 15101206733)) (node (lf 16040960227) (lf 8560181056392919564330) (lf 16040960227) (lf 16040960227))) (node (node (lf 117108257235091) (lf 837753102634795032) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013854871) (lf 136351925076026) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 6051198665889813790732) (lf 122609976533143) (lf 122609976533143)) (lf 9445818463007429755056)) (node (node (lf 118757524668552) (lf 1008905281906409524) (lf 118757524668552) (lf 118757524668552)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 909808493555613716) (lf 6241755165) (lf 6241755165)) (lf 2105593))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8043744270026546003992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 8855419052257054507084) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074083391570215076) (lf 7453376403172240179226) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1103509463061299236) (lf 5839151123) (lf 5839151123)) (node (lf 7315497005) (lf 8560226095687728234544) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309074) (lf 810733704162213916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638710399027) (lf 119861129461846) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769429) (lf 7453160222693544607756) (lf 66526963769429) (lf 66526963769429)) (lf 1728691)) (node (node (lf 6862900449933387776138) (lf 1080989262411497483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289221) (lf 7896044232040197341236) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025162911) (lf 7674755343157132083220) (lf 123710025162911) (lf 123710025162911)) (lf 3227913)))) (node (node (node (node (lf 286731) (lf 3293463) (lf 286731) (lf 286731)) (node (lf 10537353356) (lf 116558433779736) (lf 10537353356) (lf 10537353356)) (node (lf 13356277897) (lf 9150539922645040398388) (lf 13356277897) (lf 13356277897)) (node (lf 123710025179345) (lf 8191093041535610290198) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 3260743) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 116558702215196) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (node (lf 131407143526567) (lf 909835981346619424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 102266124582956) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 7231799291609604079624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192058063) (lf 8191264204709729747014) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143619768341) (lf 14630871130) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 6862999537914772619308) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 7453250294686092181516) (lf 16711950553) (lf 16711950553)) (lf 16577781975))) (node (node (node (lf 1335435) (lf 3277089) (lf 1335435) (lf 1335435)) (node (lf 14966579355) (lf 8855211858086892765208) (lf 14966579355) (lf 14966579355)) (node (lf 15638143113) (lf 9150666023434607001652) (lf 15638143113) (lf 15638143113)) (node (lf 1892579) (lf 8191327228716233981974) (lf 1892579) (lf 1892579))) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 8486276978811053899804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 8486529212276024311894) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528037642341) (lf 8191291207615796346916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 125356405981236) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 8191093033839028895752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074449) (lf 8781623067663315697738) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48930482233353) (lf 16643981323) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 7822338316140471222316) (lf 4765294659) (lf 4765294659)) (node (lf 122060489179290) (lf 8191029990041315360788) (lf 122060489179290) (lf 122060489179290)) (lf 1711431637323710524))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 9150422813661565763608) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 8043735291414593568844) (lf 14698520779) (lf 14698520779)) (node (lf 107598678058756990325784612) (lf 7674611231267590848538) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370723245044590002182) (lf 3342687) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8486340029205837201436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 9150621011627589025888) (lf 132505178579089) (lf 132505178579089)) (node (lf 15235375275) (lf 8560262121186212380714) (lf 15235375275) (lf 15235375275))) (node (node (lf 86321931657349) (lf 963853892469833752) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577257623) (lf 123158993305676) (lf 16577257623) (lf 16577257623)) (node (lf 8191327264458147414166) (lf 7010429357724455305228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 811059)) (node (node (lf 50031738740763) (lf 1008908580441292858) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 8265123224305089069100) (lf 13758931139) (lf 13758931139)) (node (lf 53332690001999) (lf 1071938082556870676) (lf 53332690001999) (lf 53332690001999)) (lf 3162371))) (node (node (node (lf 1122439) (lf 3277113) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 9150548914451132366872) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 8855446073854818779212) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273482311) (lf 7674755346455666966554) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8265105201110486532124) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 5534653800828964536328) (lf 14295916691) (lf 14295916691)) (node (lf 1941677) (lf 8781623053369664536624) (lf 1941677) (lf 1941677))) (node (node (lf 1237015) (lf 963856091224653852) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 131955757547606) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565912) (lf 6125012663782550487052) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 958549)) (node (node (lf 8043618172539877081226) (lf 6346382606463792283672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 8486340042399976734772) (lf 1630279) (lf 1630279)) (node (lf 8265145767599913156766) (lf 8560262109091584475156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 125354526933016) (lf 2214846491) (lf 2214846491)) (node (lf 15638143175) (lf 8486466143189543338036) (lf 15638143175) (lf 15638143175)) (node (lf 140752589668560) (lf 8560081966206000955414) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1400971) (lf 3195211) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 125354795368476) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 131407143297191) (lf 936859778536783904) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 119858310889516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 8191029983444245594120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317645164718) (lf 8191291226307494019142) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768329) (lf 15301927012) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564859) (lf 8043591158634331406380) (lf 1564859) (lf 1564859)) (node (lf 1794139) (lf 7674737324360576057356) (lf 1794139) (lf 1794139)) (lf 8121147497))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 53328528793629) (lf 7822230218754297856024) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044953874094915720) (lf 7896161328929044070458) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1859747) (lf 738675003700281370) (lf 1859747) (lf 1859747))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 9150621006130030886998) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136904835916005) (lf 8191327237512327004198) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 112162668904506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 8191246156226359771144) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419314353) (lf 8560289163674697580624) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119307280507029) (lf 810742500255236140) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 8412634126500250615852) (lf 13624713411) (lf 13624713411)) (node (lf 6241869909) (lf 7305604288900155785236) (lf 6241869909) (lf 6241869909)) (lf 17181868268))) (node (node (node (lf 13221568645) (lf 3260721) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 9150503878454858579992) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 8855392030659290234956) (lf 14698504387) (lf 14698504387)) (node (lf 128108474425509) (lf 8781415875692177211418) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433745) (lf 3490145) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 8265060165114212745244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 129757540335786) (lf 7969885249331675054128) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 117108257235077) (lf 1008889888743620632) (lf 117108257235077) (lf 117108257235077)) (node (lf 135251876954262) (lf 136353133035596) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798001593970114710) (lf 7674512144379207122956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007267)) (node (node (lf 87421711769747) (lf 981902375571374166) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 8855446056262632734764) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338079) (lf 7231862348601457147924) (lf 6510338079) (lf 6510338079)) (lf 3293443))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 8486511163792654336024) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062963875027697860) (lf 8855473095452583051340) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 61029808136231) (lf 8560262112390119358490) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 8486484144393913319452) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7453115184498247565320) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 8560262132181328658494) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777027746147745798) (lf 11543830572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043093) (lf 7969687071156861091852) (lf 136903762043093) (lf 136903762043093)) (lf 2007253)) (node (node (lf 33537319477275) (lf 7822122132363240767512) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027736550504854511622) (lf 7896125296833490157620) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1004422578034032798) (lf 7674539171474529533974) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 6641602569237720039448) (lf 2080595991) (lf 2080595991)) (node (lf 15638077637) (lf 8855419039062914973748) (lf 15638077637) (lf 15638077637)) (node (lf 6778806339) (lf 7969885235038023893014) (lf 6778806339) (lf 6778806339))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 6641602571436743295004) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 8412697199984778100822) (lf 13893198023) (lf 13893198023)) (node (lf 8781695141208057757862) (lf 1044949469739221024) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 131952938975276) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 855758700152094728) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 8560262136579375169606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346057) (lf 15435874315) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564831) (lf 9150395803058917769260) (lf 1564831) (lf 1564831)) (node (lf 12765570287955624935450) (lf 8191327223218675843084) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 9445854497302812360920))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 10625473221738958618640) (lf 8412526029114077249560) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 8265105217603160948794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139264549) (lf 891797393312579610) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7527046286980775231620) (lf 3342681) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 8412526031313100505116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 8855446081551400173658) (lf 14027448525) (lf 14027448525)) (node (lf 16175145189) (lf 8560081977201117233194) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801122309) (lf 10201653272) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098977826827436180) (lf 123157785346106) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 8560262102494514708488) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107210014896) (lf 8781695132953935151192) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972861642219094152) (lf 954862086377865268) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 8043735273822407524396) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 8781343814799604269076) (lf 6510321741) (lf 6510321741)) (lf 210014640521278))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 8412670144302153367576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 9150548943038434689100) (lf 51132727140427) (lf 51132727140427)) (node (lf 130307497435301) (lf 8560081968405024210970) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695883) (lf 3424613) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 9150503880653881835548) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 7584194637) (lf 7969903263730184568880) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136348821) (lf 10470088732) (lf 117110136348821) (lf 117110136348821)) (node (lf 20938391576) (lf 125358553464916) (lf 20938391576) (lf 20938391576)) (node (lf 48934106603545) (lf 8781316788803793485836) (lf 48934106603545) (lf 48934106603545)) (lf 2023635)) (node (node (lf 120407060603027) (lf 1117010364392734806) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674949) (lf 9150620983040286703660) (lf 15369674949) (lf 15369674949)) (node (lf 123710025195735) (lf 7453376399873705295892) (lf 123710025195735) (lf 123710025195735)) (lf 3514795))) (node (node (node (lf 1188963496369373188) (lf 3309887) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062963875027648652) (lf 8412679184486756958292) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 128108608643271) (lf 936838887815544864) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288604689) (lf 3441009) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8855446047466539712540) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 5682263782215928414216) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211047) (lf 8781541999571487998020) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 12483354682) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711885015) (lf 891789696731185164) (lf 16711885015) (lf 16711885015)) (lf 8121147495)) (node (node (lf 33537319477269) (lf 8412417942723020161048) (lf 33537319477269) (lf 33537319477269)) (node (lf 15503777987) (lf 8486421107193269551156) (lf 15503777987) (lf 15503777987)) (node (lf 53332690018337) (lf 855766396733489174) (lf 53332690018337) (lf 53332690018337)) (lf 3260687))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 548869) (lf 548869)) (node (lf 86322065875085) (lf 98966247473176) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 8412670159695316156468) (lf 14027382981) (lf 14027382981)) (node (lf 12986944728738600517664) (lf 1044917583901622294) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 1324114368157466630) (lf 98966515908636) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 135805324288167) (lf 1044931877552914464) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 9150620974244193681436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 675614713043927048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 8781650085962545086532) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429708439) (lf 14228217940) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 131956831289446) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493337) (lf 8191093036038052151308) (lf 123709622493337) (lf 123709622493337)) (lf 16712130791))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 8043555118842196099096) (lf 6375858207) (lf 6375858207)) (node (lf 15638143185) (lf 8855464075059188760628) (lf 15638143185) (lf 15638143185)) (node (lf 1876195) (lf 7969930271034297679894) (lf 1876195) (lf 1876195))) (node (node (lf 95118293082253) (lf 3293521) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 8043555121041219354652) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 8486511197877514797142) (lf 16040845519) (lf 16040845519)) (node (lf 62129454243941) (lf 1044957166320730144) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 117659824472116) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 1044909887320227848) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992464) (lf 8560226109981379395658) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677893641) (lf 16107266160) (lf 1677893641) (lf 1677893641)) (node (lf 2097342) (lf 8486340038001930223660) (lf 2097342) (lf 2097342)) (node (lf 120410684874907) (lf 6051207677487115059220) (lf 120410684874907) (lf 120410684874907)) (lf 893021))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 7822257240352062128152) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 59930162274341) (lf 1071941381091754010) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 8855464099248444571744) (lf 16174948557) (lf 16174948557)) (node (lf 16040878283) (lf 8781541985277836836906) (lf 16040878283) (lf 16040878283))) (node (node (lf 99516339626131) (lf 837753102903230488) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819161239) (lf 116561923440716) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068439) (lf 6124985642184786214924) (lf 135804653068439) (lf 135804653068439)) (lf 974947)) (node (node (lf 1269787) (lf 1026919677798285323) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 936830091722489876) (lf 1826911) (lf 1826911)) (lf 17248952545))) (node (node (node (lf 188423) (lf 3178809) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 8265105198911463276568) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041038983332) (lf 7969885237237047148570) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 8486457122796149047324) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1044943973053694022) (lf 14430150867) (lf 14430150867)) (node (lf 1974509) (lf 8781587024572645507120) (lf 1974509) (lf 1974509))) (node (node (lf 7822230218758660702340) (lf 918820095219302428) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638710399019) (lf 123159664394326) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287332377) (lf 7674521151578461880332) (lf 53332287332377) (lf 53332287332377)) (lf 1108019663920054450)) (node (node (lf 8043492070650799079562) (lf 1117018059967332359) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311429) (lf 8043618184630142189620) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099727) (lf 7969930269934786052116) (lf 122610245099727) (lf 122610245099727)) (lf 3260681)))) (node (node (node (node (lf 548875) (lf 3326231) (lf 548875) (lf 548875)) (node (lf 86321998758028) (lf 117657945423896) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564335815) (lf 8043744285419708792884) (lf 14564335815) (lf 14564335815)) (node (lf 1153045214564909264) (lf 8560054944608236683286) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 614411) (lf 3293511) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 117658213859356) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 127008828350631) (lf 936857579513495584) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 936845489248239752) (lf 3375481) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 7305586267904576503816) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 8560199086184591867974) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 15033491552) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 7527082324569524437036) (lf 4228341807) (lf 4228341807)) (node (lf 15101272217) (lf 7305703363693911605260) (lf 15101272217) (lf 15101272217)) (lf 2023655))) (node (node (node (lf 1597579) (lf 3326241) (lf 1597579) (lf 1597579)) (node (lf 12819095703) (lf 9150359763266782461976) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874766020804) (lf 7896125300132025040954) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15504007363) (lf 8560262110191096102934) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8855464093750886432854) (lf 62128917192781) (lf 62128917192781)) (node (lf 1621357445551800420) (lf 8560262117887677497380) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 126455917625396) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215052822) (lf 7453367386077380771848) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192074417) (lf 8191327260602071187536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 16644137080) (lf 5972959257) (lf 5972959257)) (node (lf 5033730115) (lf 7896125292435443646508) (lf 5033730115) (lf 5033730115)) (node (lf 120410617757850) (lf 8559964871516177481748) (lf 120410617757850) (lf 120410617757850)) (lf 2105589))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 8043699234030272217112) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 8265096220299510841420) (lf 120410416439491) (lf 120410416439491)) (node (lf 107598678076771388835266596) (lf 7969759136447480545306) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187979) (lf 3375457) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907620) (lf 8855274910680699322396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 9150666047623862812768) (lf 16175079633) (lf 16175079633)) (node (lf 130857723248842) (lf 8781623050071129653290) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 99516339658901) (lf 981868290979348504) (lf 99516339658901) (lf 99516339658901)) (node (lf 104465551376534) (lf 125358016593996) (lf 104465551376534) (lf 104465551376534)) (node (lf 9076798002144061571222) (lf 7231790286609372577804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 679987)) (node (node (lf 85231410240267290920763402) (lf 963886877550231636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 8855419034664868462636) (lf 14295802051) (lf 14295802051)) (node (lf 6510338135) (lf 6125057704176870785044) (lf 6510338135) (lf 6510338135)) (lf 3187075))) (node (node (node (lf 1237127) (lf 3309881) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 8265123213309972791320) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 61029942616135) (lf 8560226083593100328986) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1140957193) (lf 3162479) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 9150548916650155622428) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 5682227753418909384712) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 8560289146082511536176) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836387863) (lf 1008892087766876188) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455804051498) (lf 136353804124246) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691900407449987498008) (lf 6272586616372495335436) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 958517)) (node (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 8855274923874838855732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1008928926708973726) (lf 693636808134836246) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (node (lf 14564253833) (lf 8855401024664405458996) (lf 14564253833) (lf 14564253833)) (node (lf 140752589619408) (lf 8560145016600784257046) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1663115) (lf 3244363) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 126454307012636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 8855473099850629562452) (lf 14027448519) (lf 14027448519)) (node (lf 135805189808295) (lf 1071967769371164704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 8559964864919107715080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1974385) (lf 8560226107782356140102) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 15301640203) (lf 2214797335) (lf 2214797335)) (node (lf 12819325103) (lf 8264952087519248678956) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 8560181039900245147660) (lf 52232909840411) (lf 52232909840411)) (lf 8121147481))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528793625) (lf 7896017195049270280216) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044953874766020744) (lf 8265096210403906191418) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1876069) (lf 747682203089240090) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3408215) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 7896017197248293535772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540220432) (lf 9150666042126304673878) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15638257893) (lf 8560262118987189125158) (lf 15638257893) (lf 15638257893))) (node (node (lf 46731190542357) (lf 1105931) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 116560715481146) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 7674755336560062316552) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 8781650092559614853200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307280507017) (lf 837764098019508268) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 8855355984270085161004) (lf 14161584323) (lf 14161584323)) (node (lf 6241869901) (lf 7674539170375017906196) (lf 6241869901) (lf 6241869901)) (lf 7449862207))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 7896161310237346398232) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 125909316706469) (lf 7305703371390492999706) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8412634117704157593628) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1103500665089097736) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 130857051963562) (lf 8191246178216592326704) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117110136316053) (lf 1035911486239457304) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252682260630) (lf 117661971955796) (lf 135252682260630) (lf 135252682260630)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (lf 2007251)) (node (node (lf 102815008792731) (lf 1008923973335646294) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867589) (lf 9150593961442522431532) (lf 14295867589) (lf 14295867589)) (node (lf 6376087639) (lf 7305649324896429572116) (lf 6376087639) (lf 6376087639)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 3162431) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682631049378) (lf 8855446045267516456984) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 936861435992506508) (lf 9150621000632472748108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108203214782563847118798918) (lf 8781623041275036631066) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 9150566931048665137180) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7674476113383164837896) (lf 14698569875) (lf 14698569875)) (node (lf 15906676909) (lf 8781623061066245931070) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777031044749778950) (lf 11543863340) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 8781343810401557757964) (lf 119311441764505) (lf 119311441764505)) (lf 2007221)) (node (node (lf 51129505521691) (lf 7895909108658213191704) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217821735768159698950) (lf 8043699249423435006004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 8559982887014198624278) (lf 1843297) (lf 1843297)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 6862963498122637312024) (lf 4228112411) (lf 4228112411)) (node (lf 14027366537) (lf 9150566944242804670516) (lf 14027366537) (lf 14027366537)) (node (lf 6778806307) (lf 8560181045397803286550) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 8486484176279750525014) (lf 14966972619) (lf 14966972619)) (node (lf 9076843046387410583718) (lf 1071971067906097184) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 136350985551916) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 882780298318970888) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 8781623065464292442182) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893719) (lf 15436177510) (lf 5972893719) (lf 5972893719)) (node (lf 12819325087) (lf 7527109346167288709164) (lf 12819325087) (lf 12819325087)) (node (lf 12765570287405265141786) (lf 8560262104693537964044) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1153058410315284712))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 8486313005409049673752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175202411205714526218) (lf 9150548933142830039098) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 55531981545509) (lf 936833390257373210) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 3359067) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8486313007608072929308) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 9150593986731289870426) (lf 15101206735) (lf 15101206735)) (node (lf 16712016101) (lf 7305793452179133595690) (lf 16712016101) (lf 16712016101))) (node (node (lf 83417800140907063963435012) (lf 10200743947) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566636692) (lf 125356808634426) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631447) (lf 5534689831825006821388) (lf 122609976631447) (lf 122609976631447)) (lf 8892402629997261095088)) (node (node (lf 118757524684948) (lf 963869285364187188) (lf 118757524684948) (lf 118757524684948)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 738671705165398036) (lf 6510321693) (lf 6510321693)) (lf 210014103650366))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8486457120597125791768) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 8265123241897275113548) (lf 59928820162635) (lf 59928820162635)) (node (lf 9003074085041039229124) (lf 7305793443383040573466) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 7896161312436369653788) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 1103500665357533196) (lf 5704933443) (lf 5704933443)) (node (lf 7584194605) (lf 8560199074089963962416) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136283269) (lf 774704900767711239) (lf 117110136283269) (lf 117110136283269)) (node (lf 171531867422744) (lf 126458065109076) (lf 171531867422744) (lf 171531867422744)) (node (lf 66526963769431) (lf 675616912067182604) (lf 66526963769431) (lf 66526963769431)) (lf 2023603)) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295801989) (lf 9150666019036560490540) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195727) (lf 7674737328758622568468) (lf 123710025195727) (lf 123710025195727)) (lf 3383707))) (node (node (node (lf 1188963496839159814) (lf 3350935) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1026919682631049348) (lf 9150611964845915668504) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1695823) (lf 8855401042256591503444) (lf 1695823) (lf 1695823)) (node (lf 128108608643239) (lf 999889283538255904) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436088337) (lf 3457393) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 9150593952646429409308) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 666607513789169672) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211023) (lf 7969903274725300846660) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671562903) (lf 12483387450) (lf 10671562903) (lf 10671562903)) (node (lf 102816283967642) (lf 136354475212896) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384921) (lf 936825693675978764) (lf 14564384921) (lf 14564384921)) (lf 8121147479)) (node (node (lf 85837127663781805736280084) (lf 8486204919017992585240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430101703) (lf 8855355988668131672116) (lf 14430101703) (lf 14430101703)) (node (lf 53332689952801) (lf 882787994900365334) (lf 53332689952801) (lf 53332689952801)) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p38271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc25c50a3899203aa850c03b014121168218844a13f0c247c18fdea04712040329022a13b01941f8509b819a1fdc48d889f096d3f967f280cca133019400380789003200406650978bee090284ac065032a05ca43dc0cd0ffa23cc43d8392900717fc4015093a086228a3e9c0650fa5419e0ca9066a1231fdc06647e58fca24344298308a11f019403f500da01a0332142c0cd0fee246c3f0807a84ff09fc142508d83363fba845cf830611241e49189070ea1420e0329082a1130b9c7f7508786da0e4a842d04310a5420e01f8076a103065407b82db1fdd41fe0328078a0fb01940208078a0f717fc25c4fef80ca406c465883d050600440028feea03701943f4880d203540368068288a0f323cc43d50778e6e0c527f8c0cd1fe209027fcc017019a3fe43e848479196211a83ac06f046214dc0c4489190fe224241ac83501993d9612682748ff31fe40664803819a12e47b287f6827f00f403280f703e201e4401813ea0e7411411e507180ba41be1258274a0db0194077809d00f21fc682187f0852f0db414b506b8b66138c2e4859aa0d3023414b4873924621ca833c06501ee085c11e817120cb404441547f5908e232c3fa50338122041416390328fab232c3ea50638f5a24444918920a033034c06f90188fbb1f7445850619262230649188c09227245448947ff8ffe033282fc38d074d41764918381062e21cc1b8505b9176235c49a48ad924622b282cc381062e0dc282bc7830b9e1ef2496c92f125a3efa401c803123a1f8a82acbd10bae2f2a829c117207d414624d80eaa09f129c2f847d982061f62421c0cd1ff2210a420c91b108141360818084a09718342a85049849219d41455047921a20e2822c82b208724343f25041832a08f281fc067019a403c0bc4871925e21c2428c84310a20c123f7c91d0fdd40f642783089eb31d443d68f59120940ee81b87bca0731da47df90378f5a3d6449647df8fbe24b43de50359e8e2362819c0590169409604680690492409414c883720632474421500da01a20e2803c069204920d63fb891b0fd91f66048804f01691f5e44880cd0fb220023e7c835107a1f3c3eb87e1111e401a817c7fb01991f4e06687f70ff61f3c3e987e11116401e803807aa05b0eb4815c0cd07e21fec814c90d1115409e41e88cb111d40961248284a0470ec41f85021876214941fb501f822e404a80ec06701f2066c404c0cd0fee1fec3e787d30fc2202480dc077000605c2183c3070199214648e8850a03301440425017812e12540755015a01e0332809d00b019940464868808a01f2024806c90d0ff5402e3fe8f7f02e140260668721060f1ffc18388578fae215a803c00707e1201648d8804a00b019c01f80f7032a400e03b8fd9819a3f643f0481791e6205a800c887104d3fae7f588349fff08740b84ffd923620d27fdc06d0109204e48e8812910f246c4434ff9923a1fe27f2cfe50ffd3fde0348283047a20d448d88269feb08f47f9c0cd1fe33f6441341e9812607a2405c80b11e620ea7f7c17100ee3fb64028feb92361f827f4c23d027e20a448e88029fcf03f47ee496383e6258a7f2c2831fc71f5c41e4fe185f60d5213fc83d019a1f5c3ff427784ee007c13f41ed812607b27efc249050507b609181ec9fbb0c0c7edc0cd109e3f6648d87f69faf01c417d824b052523fe39487db8fb623fa7eac38d1fa71dec3dd8fd19e921e6a7e7c021006a09d27e6c4ab08e93f2e04981ec9f931e440c0832306a53f1e3ba83d70a213dce7b988708f431dd42ba87a09f8b095412b87668fbb1f7448c4fc38b7e08e43034fc183020d52054c0a908f907fe0e581fe9f7f1dec3de485d924621727dec14f1f671ddc18c833a8c131eb43048fb312413eee3c58faa9f73093c01b4fb78c0e1db426d88d3115e141a7dac05904f13ece49188d09f6305441054faf8eea139c2bb81510a253dce497885a90bf1eb47b9885e9f5b1e242be8fab8f8a3ea63b887a0921324243a84fa7899a1d027d2c821115f24544574fa3915622fe49788be9f4314a445588b5925e22d27cfc91510bd3e76189830d01d53e6e054820c9f330bdc1564f978dd63e5622684749f271ee4393892d125e23e27c8c6051f1f244c48a88d29f1b1dcc2884f8b8a8a14f40964f8980da042404245538776154a19cc77706713e1e08d81609f0b0584018827a9f0720d448d884e90ef246c43b4f81911a3dfe479880a8d0b19f434287669efb0c6c19c4f7b81ba038c01b4f798db63dde3b586511eeb1eb446e8f73922a2492127c24f04a21d9a7b8c73b0e8a0bcc7b7c4a701d53db609084f89bc337ac6d685211bc11e963e287a49ed71e1c3d148c79236231a7b4c11b02c53d9e4438f659236227a7b1c14304ce00da2f7c2f30e29154e04b849d08ad15362a9875d0a9911b604b83b508d917ae2f780e70bd53d8624c85f088db11b424a84569ebf09cc13580369ebb1d5c3da4f5b8b321eb445f8f59925e247a7abc25305593d5648888db9246236a15bc2b71ea71eb44268901124d3d463ab8f4f8df21ed22ecc7650eba08a411583528b3f17642cf848d0f713d362d9859a9e9712fc26880ea9e93243c7a3c92f12593d1609581e69e873d0c646855b19513d0e2af856518fd3d0627584ed006d3cfe2d985c909c61662234c6dd0b7a11a23cdc7690f35) (ReplayFast.packedGroup 6 0xb9c10f8fe4a1c300fc03d4f258c6a4382786cf0d090a123c7844f0d9e4a120c78643bf8d161a443b343bd877e0ef43b3515991220fba421c08d05c60db442151579fd60a2a8aac24521063fac141515386320ce28a8c7c9074d453e251840490bf217c19a514d80de08bc075514b8fc23ff485951498fd622a425c51478dd61b528a2c6270cbd450e179872f0629450621681be80ef03bc01d8076a27f1f8483f513d86da087c0e74399873203aa89dc33b04f5435686a809ca2730bc411990c6a26f013c1788109058e0c5405c83a10de21ed27b7c2331edd44d61d087b4a2671c54898c62d0da944be2b984e71f8d44b630184b4a2570eb41f751298e1203aa893c6ed05a5449643f883ea0e708bc0379072a2470a2c00a83f0a243129c885511f86960d0c3b3511d85b619c438f87049edf0bfc7b7511b8c4e1b5288ccfff10160a2288bc6e70da90dbe18b836ea22b180c11f511381da423a888c24f04f1443e2fe851f047e41940b9510d8a4a05e2885c2ff0e2944263d883a8a20f1b54313863504f944161d98404a207146c3348404a203093c13e50ff8ce643f61d683f0a1f7125c20250f9899e1d1287bc2ff21eb129407550f3898e1d12428c2d910a20a62878c6eb0f6943be859880b1ffd43b645d8750a1d720147ff50e9842a43563f9882d0479432637682d0a177069c83f50b58606414c4294845908a01ea1dcc3b9076e1d9a850d07f213f3fb47ff509d924a23543025095832a3ffa848c2af21b90d5e0c4879106a10d3e1a7875f06ad4206144907ba04e0fc2836c79906c1414e821807a9fef03f47fb407f80ca01fa41ac089106909fe034827ea01b01a48065049891242ea812c2db213d1f3e03587cea00b085c8024f6382a63d8a14bc08d052d408607d84b49f0b121483d492f85ba0c22495c08f216924a61739052924f01ac82449238916408209fc115027d2486044906c923b01747c2491b842e435248ac0732191243610b90949213085c84049018906427247bc089214123d6170902480f7019403d407d80ca01f2326c76b0c99193e3b5864e839f022c0e7428380d20a0a050c08901410a66046829883a3022c0e841d38116074a1f9c06b07e50fc603583f0813b022404e443f811e10fa1f7c06b07dd0fde03583f687eb01ac1fa428780d20a1a144c069051105e6033817882e7019c0b9417580ce05d20bbc06702ed05c60338170887b023c21e4441811e110204fc089013d028e04480a288d312bc23443358ede0cd2284c76d0a1114363b6850c8a171db428545078eda141a14ec08d0539110e04784428a0b1db4282429b811a0a6a328c76b0ca119263b586488c971dac325408580de0212479c915121122e648a88b891bb245446e48ef9246248244dc9231135212e491884a903f248c40f48eb921a23aa435c90d10d5235e48d90908f9b246c3e64893923623ba440c91b112521d6440887490cb220443248259102209246ac8d711a9231646b88c49177235c45d48b191ae22c244ec8d71139208e46b882291cf240447348df9202237a3e8c92f0fa1239649788e490ff21fc47b48cd90fe233245ec87f117922a643f88a89197232c47a48ed919623b2437c8cb10dd20ce4658832919323cc464486d91e621b2416c8f31059005e48e8016910b247444247ad92561eb2492c9290f59248649087ac923f247c3d6490b924e1eb2482c9250f591d4648587508fa324143a840178fa2005a3e6c7cd002d439e07b807780ca01da872c36d043e0b8c1c950b380d242ca7ffc11700ce3ffa3d0c7890f413e6604a8f989ed71dc47b547a58ee21e9222bc09708ad02f604880bc8173024405c46618ee6198219ec77706790a4e0388292855b02541564f57812a3d5a3cec7710f39144e3ba8512816f024405b40b5812202d205dc0910175062603781888cbf1dcc32f46678ee6199a331c7730cc519963b986648a331dd428c45158eea1452288c7750a21145e3ba851686771ddc19d433f8eee0cfa3cfc7710f3d1e8e3b887a29e8b024c7a241e78126079a0f2c09303c907ae04981ea9efb1ddc7be507385fe414203bd07300ed438e157832b04e901fe301807ea1c318cc01b484d9202213286fc7cb0f69437616e80fd0605436e3e583a4a1b3419411e504d809e01b4826440580e61012843c5f10be63f7e27785ae90fb232c43e487981f2423241cc2e700d2087c8438fdf1072243443c489990fe226286bc0531f1102160288084907b131c23a4811923620423eac0170faa20f286ac113031a05c2869c03307d543462539044a19f092c13c50cd88061542421c84305391ff60d78240851701a414540cd8ffa0332865c58f0c2d4326086849701d5431e08690c5893203aa41ac835014102160d98084a017019406680652015430e39084b6a183133c30b50bf811a40fa85ec8870fc142ee032808f0fae408a84fc065213d42e63908308a16f419412050b58762110a859c2e11fbd42c6086900ea15b222444ac91d1129403e04a82ed01d51fde03280cd0fee246c3f0807b000a09fa445c06521591fee066900f02e501e606687f70ff6246c48687e1111601e400383eea15f03343fb87fb123624343f0888b07de42b6003807aa15715e430b50a9820a411603882ef01d501fe03f90450481414e10f808b20a5429e2fb84b4a14b)) (q (ReplayFast.packedGroup 6 0x1a7a84cc7e7111a42641f753058d961b3434c530385b609fa980c7cf05154bfe190837aa5fb091497dc2e905154be625a9053a0a6228a97bc62d0dad4bd63449272a5e71c44316869885830bd416086e706293fd623887f5876a115a2d1c2191fe90a5e2d18fca839f0db41598297039e000c00887f4852f206440b88470fe60a5c002809ca5e3165c0e947f585b21fd2977c21d022e05e2976c3c30ecd4bae2d285528e870b84145473f8e7e1ec43a15175888a45d2974c3e900ba1992973c20d042204747e54a5d852a10ec36b49fda5ce29744fe813915c9297609a813b14b94b9e51e8abd026e301a972c06f031200ac07552e380e20a4c01680eaa5c31df43cd52df89ce4b763c88766a1f710d487d8438a5b7192c3a58506a42b16ec90a52d9841a082c02b80b8a5af113423d52b98c4a4ae296ac62705421b42969c7910a954b462d985cb0b314b3e1e883e1006d434e00e90d2a59b161c8f752cb80b602f2898c097012a44c2964c6f70f694b1e1d292c586021ca2961c8dd11f94b063c3879f8f8a1e7a95fc091012a1bdc13782d2a2af455c03d52bd91564aee45a852aa5731adc32f52b78c361dac7ac4e1b812e024c2d64d639c36359c22d8d629c3711842318e1aa56b1f141d352b3895e4272958d2470c0d47d62be91f49f5316347d447518ea24abe4588504a55b1bbc3da5213a426055c3b292ab8b16144a954c6fb0f754a9e3bd879aa54b1d8c19c44cb8de2132a951c78d21994a862b891d2a53f36fc0f98d44a53b2664354899ea53725ec13089988997025c04884cb08f14a5e2b3896b89ba141a4a4c09701264a5a4a1c96b2536250c09d8948a53704dc09a89bc92d724e44b2813912d54a6626d855d0a0d22ce43288b2a52f13a42d7529592161f6c39352938de60b4247fc8ff12154a4648588df0c91463e244918ea51f40dc3dd528d8d5a269a945c6dd12493f7e2e5859a91ef025c0498fde8fe300ec83f87f111ed4a26048809304194a1e3ee8506a50b02440498208a50707ec0f88d72a503036c0678314a36f46dc482527fa3ee1412831c76920c516063c485811f5549f60fc8d80a4f70bd41298292a4f341f493bcfed02e149d6177927284b3096412d8766a4e7092c14952718be6034c26b50ad89120ec41fb90ad088549be08684d6a4db12341d8867507ed49ae33a83f4a4d3045c3fd5267811e122c46b526585ce089c817419d833a05da931c22b06ee0792930c7810f75497e17682bd24bb0934156525b806648ec7a08162a4b31b6c90f5257925a243a92ac3fb006d492e037924aa4a7118422d8d4ea4a31f6c48b5179a2f20fba927cd57033a34fa830d0610b35493636b86eb08ad492e039854ca317120c8c583f4a493118404f47f585661fd2834c05d02cd1fd604e87f520d1491e46a8924a48b025417b80eaa487154c920c6eb0da148fe08981171a811fee03387faa47b018401b523b8c5e48e63c78766a46f0c3c37c80ab05a148d616c824705620a62919c4910cde0fc280ac217202a05da918c3771f3148be177831485970b2c08280b8a45b0e5419083789e933d243de522b96622ccc3568b2ca447488c1d452298f5648742e788ab244f3d1c3dc52258b221e92910c7ab2441488e89c86169f6f1eac2ac8fb6a443417c90a521f8c36192a90ec4db0ab2141a90dc67911ca236290ac4db24294866303921791aa24d290ac55920ae141c4578932a427055c19d47c18f821e7a0b5c11d03c905960b5801d02c9207e40f88d0a4230f5c28c520f8ec2197a906c32106a5482e2748fc6a41313a42885207898a185a902c7c50f69480e37387b4a403041c26b51ff8c2e184c1d49139074d193e19a874d0c9d47f63778744a3f7242c3ed872aa3f31d8c33251f7916224928fac7891f5147ce2e591f18b66181a8f7c4e90a2547b63e58616a3d70f5c28b51e986360dfa8f3c8ad11b619243a58504a3cb13a428b51e38d7a197a8f0c0b30421477e18d833aa3bb1e442aa51db8f220d4a8ecc3dd23af139c28a51d587ba1462860c7c72181474e2738512a3a3160c28851cf87c619928e6c79103020d4a8e5c7cb23931ddc3da51c7854e0dfa8e2c7c70f69470e31386cea3831f2c1d351bf889a16a28dec823124946ee3c881810aee153a8dcc3dd1f1946de4578506a36b0f6423e51b38f921ed28d8c15b0a2d46be3158629006d46b627485a8a3571d4c3da51a982a2144a307c5830c1d469e18883a8a34b0a9c36851a3923e0c5c4388372a0c7418c3cd51a186360de28cfc31706e546760ae833ea33701a444790291fc640bc006828aa333023c24688d6a32f007413a51959f3603ac048820ca327016c05b51918fde22226c8c0fb01de03e46c8518f876246361f8918ba17a01ea8c4c0670a4a248c7c081788fdb010c03380f1230e246c40287eca30f07ec04e51858eee1dcc13d51838082460607c807aa2ff18b4367487b85ba21ea8bec0f308c6011c41a517b80820fc48bcd0bd20fd45de02780b6a2eb179c27785a8a2e708a409181e4a2e31be423d516f80c209e413b803502ba0faa8b6c71d0cde1c128b5c58f0c2145a6094831b03c9459e1118170a2cb196c1f584210a25458e13b8279063a0cea8b0c0f5008e119c050515f8f321ac288dc6e9223545760f281e9025616a2428c2b1048e21428adc08b00d2) (q (ReplayFast.packedGroup 6 0x4f8e2798036a7c31aac97053df87b24ae29eec6fd0d563f4a9edc35327b308a409181e6a7af1d3c28353d58d5a1ca29e9c10105ba3f729e8c38d038e0dea948c61b0d4e1b6c94846b58d6a4b029e7c7810dfa1ee29e6c39f06a54f2e2e7852aa7930e2454953c7806e0ca49e2c4f30ecd329e2eb8ca6a787046c1aa53c189e606148ee53bf8202426a9dec7c70c294e7e3e4939ea33f0e048cf4c43988a496462153bb861e0b52902c77124094ee64588919254d4ede0b6852aa76b018423e53b3872a0dea9d8c2710cc94ebe26386bd07b210ca9d6cb090276326a9d5c7690eda30329d4c6250d6e1982930c6fd24c14d36188934c95930e041c48ac8a02b019c80a53a78ce63f425f7cac1070a2fba9d2c2bd07454e8e488879aa74306fc21181baa73f0c441d2539d823a05a252bc55f14ad468e1c091a2a7372fac1c28abca73315942ac8c18a5f303ec97c41cf85ba073a8b2c06122c9443e10d910e9087087c421407f81f601fa9cbc0fb26bd486e353921a8faf123c3eb509981f6426285cc101217149960349264a4531e0c9145271893249c28c5c0fb231546261129188a2db12448b6487985b621e2824c0fb2091409607c902483ff0e140ff533b8dda4cea94bc5b5252d4bc611092f0a5bf1dd496f526b892249aa83bc10d20ed461e0219186a1f31f1c87c50f38de243ca7c2c0ff1f0924be07e892ea72b12342214927891224aa491c2e5124d06860358922827f068409f535b80c24d6a9a5c48126954d061169340a65f08b499751a78f92469a96ac6ed25a948be084922ea4b31a9c92c521d8b76487248dc0671235470e37491c2852f08b414b53398cfe4ce27abc2f51ead4e4e1da8516a72319d4980538f83be16b29c6c4a705f203aa9c5c4af0c09242e3b7838112154e267a982b8a70f0c841a8538582724a629c1c5730a214e062bf854ca6ff00c400e827a80f301e4000800f22f14df646b800f07dd4dee36d8648a6f3463414353778f1e0d549bac7630d3d4dce31386e90cc1493692686d0a11306548445367875a01049b387e1110e3ff41f880cb051142ee0cd8113007a42ec0b880c7017e0a247f5907ea17700f44068f7f1fc61f9c14480c121754dc67f6907ea6df1d941aa506f80a641ba9b6c3ad07e54dae08380baa6d30ac486e5301a31a4c029b3c19b00f94d96253927d846617c2720c05d02d135d61c4838b173934166ba927d1c8133ee6d28d13032234120cfcda5033e06a467d53638f1e189434c53618276485263bcc99079231da490c03b12410a5e0958296a6bf180c25c50d9832e045c0f980f121b14d7612282e7050545de0819176a6b70af432d9359849a09e29abc4e90b554d56116816a906b03d4243883483ff16e40ff53538ece0ee49a8c631006d3f463bd8fd10f714d3e2dd856520c54d363e48740a6970ebc22d843ca6930b9c80653478256169c7e55345835603dc83f5343809a19141e550d9842e43640b85341893e16942f8533f8dd618cc22586cea67b2a1454a8261150d0f0e04b806f069a0d147e28767078600da99dc2a7059d486e30d92590dfa486a99cc75b0eaa1d847e2933785de0a4a99ac05b01693fe60458117043a3fe24ebc55d0ac2158c64747d7811601ac28e82210fae44aa4e8c6e10c91273e4eb89d10abe273a4ebc5650ab6275a97dc67525f54cce2da84dd0a09491e923860aa66318342ca85eca65f16940f350d581e24352996c4f90ecd35d60fd81f11ae94cae11293298a4a05ca993c733062902763f7809c86b31e441ac53258ec2145a991c24505054c86124827ea00f0b848034d378332085c1204cf79a6e118c67b52ff83be4bfa98fc5b512d54c7644690291efe40bc0058172a637189433053198ec21d6c2a85317912a20da4acc61b0c911a863c689588d3b1a843ad869c9afb085c69f4d719ae238f40fc8d7c9ae307ec0f88d70a4d31dec3dc4d1b889a1b3a67fc6f9016611f267ec21d24d133be6778cff19d607cc67e4cef99de33c40fc8d1a99df07ec0f88ceea62709843718650a31b0054002918c9e6f1bbc32f47878f0e164449e87870afa3cda987c06f00da4c3a79bd313262e038c06f85f3004a062c00c81671e6d233e4678f4720ad3cde0378da51e6d4c5e2c48786a4974b2413d4789827214323c3c7870f12492a3c3c7890f0d4c5626d85048f0f4c543c3807300de38b478d84ab00e601b44c789890a4610dc21886c10d7e1aec35283c7134626544cd84af0db6186c4c0864907ae23844c288b10b76141298ac787095601cc037806d131e1e242a689890ab2261421b84310d820f5c4d184af13014c4e3c59308a2f70eb48bd4d3581c6037c039806f0be64c4c2f8495980e601bc27385508f4b01cc037806d1a7634542908d348f0f25647d589590f4a1e1c3bc86a50d821afc4d1899b132a1bf436d8f928f13038c06f807300de17cc2f88789262713bc2a84d07833e341a987cda5261e068c988c19719f54c3e0378da500da4c36683819119fd36960d581a703363692985c28b101605e279bc06f00da34540cb8d2492b3256406f80e30afa17cc3cf806f00da109c714819b1a71256607180e101be1e7c98586690d8215f421385910e2a25642f986fd1e6d4c2e3cf85910d76255a3cfc78b0f3d47e637b826f23f20ce2984c07100de0c641aa53078c4a) (ReplayFast.packedGroup 6 0x299a03cc06b00f155560ec85aeaaa7061c8ee554f8f16553aaa8c11f02421d9aaa7c32506a15536118834eaa9709244215549814e0832aa3c0eb014e4b9aaa2c4f70b55550e36e9062aa830a9c91643998d4a3f421cbc397073154fe88583a2aa7b1bb486f553b803200a4036807307d610c2a3dc38728f5549e0159526aa7313742da94bcaa6f22a425b55358f0232d2a99c261163d54c626784369943137426d8ca0aa5f1f2ca3b552d880615e421a552b8f1e1a6aa94c58f2181481e2bc9206aa4f006c0b39284aa4b1314855c7cb215552f6a5e891eaa471e0ca8687b8a0c31e0c2eb84e320c21ee27d4c0d70be91f0e3e18fa8aa4324c43dd551f898a432a652c4dd09c63202539ca730ac63292534c55f14d13ed61268fb494d315ac534551d8abe31f2955c151255550863e49420aa37159459255198e4a0c1aa8bc78d0ece4d463179350907b1bc41eb883caa2b519401b5513a09e1a62a88c5d727a1543e1e98516aa1b416c295550b8e9e166aa84c12f29fd541e26e93d19222243c4608f4727a2166aa82c4e302da230aa81c0ff21352eee2af85651775540695d890ea9ff0f1c28c54fda9aa51b2a7dc55f0ad62992a7cc57323a553de201842e9f831e447e054f589e248eaa79c5690ab6299aa78c8b90a5553be27188c2a9db098459548c39186166aa75c0cd1192176aa74cb4d0b6e2dc2a73c0af042122de45b852aa9cb1f143d054e3a0be40ea90cd2190f793d363a48f4ca9c3172c2e78ca0a9bf16ec5de54dd81320832a6dc5cb0b9e2992a6cc5bb0b66300aa6bc3f9078953561eb948e9187230c29554d3893e17b2851c4bd214543d603990f4a9a300d427c54cf877a1012a66c54f0aa2128c2f854cb878e220aa64c20b041a015c0b354c781ae17caa62c4f11ebd240e48186049f9b10ec7e654c38ad2284aa60c4f107f60f127acc8d112623d62a5fc4f10ecd52ee45794bb0a0d52f645f859aa97704bc19d4f598f06173c7ac54b98b9e4f3a481c8d5120552de2e08c6ca96b0f6423a54b38b7a16ec5f941df83be4ecaa58c8ef12621ee28f1c4ab0b8e18123e6c12f0f99220e37791e28f9b071c10543cb8f9a220c1e5540d8c4a198aa04c4032811313e31286b70f1e313a641c6ef2819317e3778666989f100c34f4c4d98be31321acc18106b1313662785bd0b663132627cc4f0b6e320a91cc7730c4a48e27efc4dd1fbd52be2dd85b5197d52b62d98b5a833f067c67d54ab893252a62228474a94f127c2f954a5864e0de2a51c5b3190d5286037806d0381527e0c4834ea41f14443d8920e981f173c2e58c0e9477527c51d85631821527e2b5855f146d527618083a2a9370bb40828314a9330dec1be8095064d525e517856117955256049809506f929c6538856119450c9e1938329006d293e2de85b3149d4ace2de92b2a707139c9c1501f80ce407a9fcc5cf0abe4fe49345493860252461c683a2a91f05442c58518a91b05441084f938dfa3e4a9c3c395270d522e3d883a6a9131bf43558726a90f0f7435953df8dea4f7aa42c5cf0abe3f42a41c24f04e94b0635d92c0a90316447b5547f8b9e1812235c4af013611aaa3ec7d908654d4e01b832726a551ee1308f76a8f3173c7e15477872a0e9aa3ac239256151ce48f92278f021bf42e79226a8e3172c9e748c39172230a9fbc5cb27ed51be1308b16a8db51b42db85b318dd51b665f85bd18cd51ae7cf94698e9a0cd2a33c387155d51963c786310ecd02d602b81050169518e2eb85cb19555186a308cbf0b722bfaa30c5b30b7e2bdaa2fd45f157616e460d545f8b6616fc55c545d87120e1c555545b8eea1bc48d9545986424b7aa2bc5d7194951563b183788d671bbc31286b30cbd514e3c68766a8a30f1c0978516a89f513c56e85bd15fd513e2e285bf18dd31a663485bd0b7e2b5a634cc690b8a2be2a26c4e900c2017428b53d1a7a23efa3e0c6c10f812ef65de85b3177d4d36379934ca897512c2d985b915c5512e64185bf15c13e467c892a6a55f1b8c47748e1a55e2382a24c4dd288f136c6514af18b862bc2a22c5b50b823182a21c1670421507609c85069eb31ee4a0e86048c7718ec7ac54418dc20f2493f543f825e0cd2578c5b50b762bc2a1ec3c923cd50ee07f85a2a87316d42dd8c1a98bf16d42e085bb18bd50de2928d58a86b237490f5433899e45aaa18c8ed111d37366e688e0a85f173c3dc542d8f160d42a15c565184150a619094278f1e0d52a12c4ef25a549fe3b6927ea8471db4a118924a7af4f5c19a542391624e12a10cf9d0751507e3c684030a95507625586fb0e754bb61e092eca8371acc9b154198f1e1a62a0bc55b0aca3292a0ac4cf0e754ece19093b295ab1d742d54ad395aa505456985bd15c550562df85c5189d2b562e085bb0b862b52a09c059016d504657585c518ad503e4e88f55254d3736458850c9b7b36f46e681f31ab9503631286b30cc1502e967865ea3ef47dc28654098f1a1a62a03c5cf256150162178055086d327626e84db1939500e2ad8aeca8031dec3c08cd2a7ff0de411581e6a7fb3dd432553fb8f1a1a8a9fcd2170c094e4e04b803702c24e4a7c7c6071f1e1e6a9fbc5cf19394fd61f291b0a7e71da43b58c28a7e3008413d53ef80623f2a9f6c4f1006d4fae0c09380a7d31dcc8d953e7916223829f2c38d273d)))) (q (q (ReplayFast.packedGroup 6 0x33ea4a5cfab13b91e96037806d03821e944a5856b19f51e96037806d038201cc038855f19f657f43d28f1b1d6a38b46f093a7217501de012801900ee57c40b3407780ee57fc3c38971137e2774037806d06b6070c4a5497180ee57fc3c380e301be17cc4d587a5131e037c039807100de009400c855f1e363ad471693a712e207bc0b081e7031639cc7ff880d1fc6446414380c1000a42824b8c98f0abe01bc71687a512e2065410b90670006439a4b8c98f0abe3a824b6c2e7072501de07180df0be657d44b687a50f0e13a42d5898f00de01dc4e489732bc246a4716895b032a3a8203bc7a500de01b401280190abe01dc0f781c302c101de0388eb500e63c6c9d384e90b56037c037802500ee46a40f2942912e101de0378e2d004a00640b082071d4236740ca821700ed25b63c384e9137e2774afd896d23522752afdc4e90b5627260128019139157d627480e301be17cc2d5898f031e009400c85cf137e57d44e4c1ef13920582afac4e90b9e25b48d495fd06b63eacafa55e18aae263c4e985612352256a82ec5bd11dd139608984e50a552b56248824520f5063e0c78979139e57ea4eac35b1295273e1ad893c928b10ec367418f928a063c3c896052bf6273c4c7960d071a495c35289852bc22b5426e89d495ab136caf049cf8316038c06f85f30eba0344037806d004a00642c58fc71c5a34ec8d480b703ce36744e5ce73007603bc8504945931e57ec3c8855f1311063e4c795fb0f222b540c7855f0ad6273c4e4894a831f063c56a81c72c0a25e4afd877900e201bc4e4834f071a0e543de835b126241744a249c981be01bc03680252c1a0e54b04418f95aa071c071879101be17ccb028979131e57ec3bc806f00da1e3c0c7960d071a0e543de893110e606ec82c812f139648544e4418f8f2601cc038806f00da009400c81670b263ad47168d3b1e3637ac0c793a712ad2b563c880e301be17cc56a560f80de01b40dd560d80e201bc1a749698b7616fc4b4538b8b7a4e2ab05c1cb20d558260f281512c0f162c0de56058f2226242e7898eac07487409781baa74f19d49d356018b9e1e1aaf0c5bb00e601b4b008931126a22b446a85052bc21812b00c77900e201bc3de838d069d57fe4c785cf0b962752afec5cf129557ee3c895f7931e57dc3c389aaabf30f7444155f78b9e2622afac5cf13b957ce7ba89d0abe301bc03681c2ab07172ca8353098f224c22011c79100e601c403780190046009c98c85510eae1d94ac155ef8b861432af1c58b2bc557b63b1875b06a91f4618b87d0abd74a1c3cd55e98b223eeaaf3c78f26114c9637b93250cc957968d282a728a9469637691a4abc70f7490455e1878e12ac21949e187ba4ae24e9c51b139e274c2ac89e0abbf1a54ab355dd9f6609ea3eac2450faa4d7290dc781243542e616f90b8a2f306348bc4f0d8b8e3c32acec6e72b3956ae0599170a8971f2c30a4af195e2512a8e7c6f5239d4b5e37592d6a30f03c48c3558d8dee56aa9f9c76f27e5496e01a925aa027019c80951ff8f9647fa43dc21910f53fde16d8ff6a63b019c98e55838f2255e41aa94bf2b0541ee33a907b25f545e610b958ca133065484c8f7f121a004c001917899fb022c67e52af8ed64abaaedc605242e1ef2aecc4030afe10daaebc76b11dd5756187830b01d5574e2db8904aba31dfc2b1879aab9f161c2894fa58b72137409b85071f4a07faae6c5870c25495e92b92a6ab9728341ad8b24a777029c9dd55c989524fec2f555c78122025c23d55c5830a4c62ae1c18506a95706ab49570ab7f05ec1aa55bd8eba1d7c09655bb820602e2adcc62907aa197a0e7d58f0b5d03ce07981ceab6f1d8c3ad8352aa6b1deca9a55b584324352ad9c6930ecd56c62e38612ab5f1e3c34f55ad89d213b47e555ab8c5609a4330420f8242083aad4c211041a047483455a780be059aa31c3251f95328ea318ca3197d569601b81db2931568e7e580df006d52fe3c894beaae709ccab955a184ea567e1258fc0a4770c6491d5497a92e2f5aacec7070da14f163c693c498af567464785bd18ad56762dd85c118dd4fbe9f782acab1f025cac7559baad24b72accc4990be555160ee9544a5bb13bc96e5087a10e16b2acbc2ed05e61b42acac2ed0559564e1148188863f189c330831f00c2197aac8c22b1f95465e0189196ab1f0ed401b4ba3870e0e045d1558d822605ca523c565148d3c362458f0c86df0e041b7558b8ef6418aac4c3c108ad561e3b2833aab0b092cabec35506a208bc0c454c58ee655f43b995712989560e03780369f53034c7d453ab8ede4eaaa9ac7832a6956060c08fc123b6529e17d82929d6f529c2d74d3d9d4634f47758e2f12123adaabfc1d5041555f618c92dca88f112423a435786ae0d3a652cca5288e321a0ecc1d90b5555ce7af831d2ae555ee3c795690ecd55e61aa9577824e1d9aabad56906a155ce0a3833aaae31e449e252a5a54a1982ab7c147006d0c7e31386d51eca198218ec31d063e00da7a4c77b254e0e347a45569864655a2ab6c5330ecd55ae0bd81bcaad30c9401b556785fa0a4aab2cecd1dea0db473a5563840e0712651c5cf194555860bd834eaabf0764105555d8f2213cc1928766aab73d0401b81490a2555660598478aaaf06041a754db8eca0d428d1c76f2345299ea6d8a6f0bae) (ReplayFast.packedGroup 6 0x1a5401a8404ad97085c2908176a6bf120c9af56c9890e5af23f8c06107d503be07787f0ad8f116cb0088a19142225421f56c580be05a2b00c45b2c015b0e17487f6ad834a7c16956bf881e1a62b5ec0fb0972424c83f56bba4f649d416953958e0e4e52b5cc7fb263a004c1f749ff93fe2b9c09c8abead6f16ec2df8a8cad6b17c484380eaad6704a40f253118dce565c385873ca61b072c8304da59b4a4c4498650d99cde38ac74e90d91b355ac62e185c518a55abe2739452ad5b101c32f49b782ba4a124dac9b713760e0c4da564b87b2592ab55c13b0a154a7694e89bcad53025c04a91168c1712bc305529d8ab62702946c4db0ab6141a6dcd3b1251a4ec404a959d253934166828db8ad4f160c86056a587ba4e0ab51c58323a926de1c08387136d4a7e00d802d04f54a7694e929ea51b2664946929ea10f037406c80970126421a6e9c7b122650ad615a82b31ba55a863769130ad3f025c04a92f6ad3b1d7c3b18698ad37024404a9292a53f5a6c4d74585812202542c282d09b634a7c6d84e359af238d40fc8dbe8b0b024400d8095005a1bdc13d82cc8aeb037406c89490b0a15d42f6569b8d4a1e7a6bdc1f91af536d63e491fc9ae335c46da53758ebe4dd2b4cc091012a35246a282b11a9519166a286451a9d5a5e04a922cad2b139c2b88550847f07cc11f5693a0520fc28f4c095012647a20bec14502fa15dc0e05691806613d4b16c5af2c5a16a2b47caeb0b762bfab46c5bf0b762b92b45d49905465292a4cc03703c652621bfc44508f10ca63138033054e0ca48d2911b06fe12840f18456a763025404b911a87d31bdc1f493b0a6770a9c99d968985a6041405b5687a4f64ce436853d58db64f52b42c5ff04360902b41d0d70751295653c84af14a9421684290b89eab3d5492c4cdf9242337ab40c1a70666281ab3fc3ff0aa159f60898174a8df51bc5bc543586620ccca1a8904acf704c400b56798a8a587ab3bc04f038959d62538698ace7322c2b58a5e94eb15942b48a74ace32bac09c8ac28f6715942b48a768eab134c3a24107820e040c21b47538d4a1dcc3aa87530f5e1dc43ba87b30eae26145ae898716c61ab43548b6116be100c2a886990a9608c4253870f01d6134c3a28109086d3f6e0808fdaacdf1bb431686d0acdb554401b566b8eea0d441aa822f2af24b7c0c45669a41229ba9aac5af26aa16a2b33d1e7274559963b383410d45598e02b80bcacc31bdc33043e387c61442ae0d5c1006d4e3e226938eacbf129c24f917eacbb13bcac4565b8b060faab2cc21d044238c2b2bc21d042a08847024d0f80ca019c0358d0eac6758cc841565589ce594e3c881810aa156ee3ba87b4aa1b172c93447bd8f0654343de404f809e56ea8ddc4e72375594695085712c9f017c2884fa1a62a136c7d0564d8dda0a9c1be83790ec604a499786d4ab3b18b4ace564b8dea199ab24c11d024216aab23c70722fd35b60fd81f11ad959161738288a9b71d74a6d5391811a022c729517989224e427a6c52122f1370e2e58f47117e3d343dc4dc18eda170c4774db59b6a35426d9cdb31a8d36e66ab8db903e637226dacdc303e636d26d9cdb303e63702b21cd4f1a8e35442488245075a41eab20d63f170a2e2c3538b88ac7f58fc5c186ab170158fe35486ad170d58f641688549a27065c0d581af1a2558ee12c82aca2bb08ac1bb915cac73127c3fa48c389c616dc4615637842e065487356358d060a4ab19d085060537ce10c8df2ac630ec424483f0ac5f160c289562d845a0792988c1a31b4a4c42b15c347074535be046808b1add3f6e16f8fdb2171589e10b9626ac53085c0cb9627a16e05c2b12c08d05b23f761588fdcac470b64184562180a609ec13a86f70cbd3d861188f60a22b03fc88a55938246564a7c3c0511f0d587e24e83bb0809587613b90cf2c370c6402e833aac33466c1f89617801e005413f5615a67249d433256138926121c30249718dd225c2b08c44d0b5d1bfe37f85d30f71583e3c684030d4558360c081c2ac1310048a651f18b9247c2b02c35b171d580624084b6abff0c7401b814306754ee626d855b2772141aacfc3192b3e5602afec6ad0db657ee3b590630e8e4ff2afbc15d1f655786af08a290aca288aafacbc317ae159c51755e18ad615a45df523b8eee48eaa14c6eb24094b1e37e921f206a236c1c688fb258d4f4e37e925925864f529d3cef11db2365c7cc82b31d894e56316869aa6873d042885201890a089c9e9511981d644361ce83a2a18b0e341408350a18711542d45035a4c240d492c50bb870a23ba424c101090a3f72237c0612b1d117e237920088bb234449886050e3a1ee21b5c10121850026390810105ca120404580090ff2226443f9031087e4e54382829b08ba117c2cb878106da0dac81d4009909220040048298850b01941424fab84ea477c7cc4f1b88b64d0a75ac4830a4244aa6f0c10b00da08cc86249dd812a0bd407549d589120ec41f7425b855a096c36749c982464cba4dfc21d02e525ce112910c92e3189c368495b895e18224a5c3dd0dee4ae23d2c7e720fd01deafb807712f20d6cb07893c80ef2624afb807712f2263c1ad812f00e201bc1a7838d242a26142c5893c8f0f58044c7407781c6037c2f9818f131e01bc036807703821e944a5897112b657f43c349718ac2)) (q (ReplayFast.packedGroup 6 0x35c0698d4f24a641f43f087eb110222a49a584b50b2a17dc2ff85ed1ab15cc610c82dd11ad5cbe1f890bda17a423ab96c3471a9a0bf47f5817b02fe01bc0c58097094203ac0768d432e525cae3658d48ae53086404682e3019a168c83c81ef21ca0e4c6a0836303c95c9e04682e3205d55d68598d489fd73fdc0e28ff719d6030c0658181031655d46aa84830902121c6a88d531aba1024b0f8d4f0cd21a5483e8feb1a8d55d623f818102fe103c6a8848f2aea35627fbc1b71fed3fae7f58288a1630b6c1708d4b21623522b91c49b2aeb18342f94ff7aaea35547fb8d4d08263544248909b05fe3572abac18100de120c24084871aa2354c6ae80970776587cb91878f0d2a0204aba4ff79fee042c0e24ff7838a350c0bd817f00de062c064847f08263544244848f0922354c6ac8d5d012e03ac17e82f905e6351c6a48d4b04923fdc41c81ef265e3502b91c097090a121c6ac8d5d01063dba91ec3b924795c560388cdd210641fc6a280390496010401b83b91a9d4c8e0c581b120ea355a896c213042e085469f8d41036e14dc0918188912f03fc1d8806b0902023c8968d4b2c6a4c8c44b902f042e085469f97151a815c866ab81b720e95c5624084430b2a08449ec512d81fe0ec4240806d0212109492997151ab25c84b918219042e08546a68d3f1a8206dc0498d571ede44b46ae88a320520fc433a9725868e351ab91d72103161094929971301fe1204301912d114b22944168240ae435c546ac842524a6353c08480ff090210b47fd8d57003a44b4451902913aa3ad428d8d3f2e3f08c40c45715884a494c07f84810bfe12d445190292e2a2752991c48101fe01ac04796352646356410d85ff11ae227cb905323ac6a12041d8902907e219a4823971f0432085c6a68d3f068e351c33a9323050642cc6ae8d45048635248908053234e3eaab8fd63500d6023c24080ff11ae227c21680ff0902355cb8f912cac6b0b5c16c82db05be35246a38d5d04a658d2b90c483096a5c7e2129252ae3b352c08082df0e4249ec18282b11a9117462e884b8add7094c12582cd0212007c7fd8d5b2b1a4894188828f2c8120c62438d5c8a7300b41258d452e32094c00f84191ab6095c20686630c8a5c6c8228d4f009a3fec0c58413082e090c29c82af04ca20c441682131aaa355c6a180ff2dd514e612582531a8a10646ad8257081a198c322971b0826355412a84171aae48bc58c87c91a860cf430186170a715c6e6a48d451a960b341588b18ae33095c1298d4904be04246a582cd056210642068d5b0cc6191458c54379ede50da84dc48f21363562b8bc7b71ab15c5628e9713885a355ab88c0fb00f550c6a1883f0ae1f23b48af489382021c9425c4847885a356a2e8c4911202408c1fa88471aa617444498d58ae1b19bc3229233286350c43575347873a0e546a19347042e065c91f8170ae0f0ec41d78d51081a353a990c069100209fc44c8015088544fe046932091d30a248068ffd000244fa358c42b1ab61c7c33a84910852355c3cc86b111d2221c7fe9706ae1710ac6aa50b9ae12214c85c57098cea124481490472e0f0fc4b82c01525f55c0e080970185d245e288ec0fd0436232a84dc4890906354c6aa80971bc121fe43f8d492e02401a43fc4a3046601b466e82f7248a0ddc14b8d43042e34fc8b9834b014e58ea3f2c0bf0ce2401c41f887f0fc9422e2098d508fcb1c7c6dc82db223a121c2498d551ab2422c00282491a920bdc6f087e519d5422e38f867105b6422c14548cb8e3e19c416d88cb001a426ab80c83f10fe1c12465c2db00d21ffc4658704ad8719c48ab96c2adff232c45356fd9e862e2ab7dcd592df3086c6a156f78baa12e2b7acd43021e08647b78d4c8d17355433482db22ae36e403a830119ba1fdc2418487090a35446ae8d5900e6350c0878f6f1a9a242469f82310d15455e000800d22ad5bce04784810fed1a2e1fe84031b721a2c33480732c8a3ff43f0908f00f6062c01c81892de3049cabd512590f234fa7f7cd3f249e3fba4e4c217042a34fc478cd4104222722449c4832de223c44499029113e0fc41b58015075a11648928d4eade30b7c39084830e095bb66a09165842a350a892c2df0e42120cb1c85a51a82087c10e8d4d1a7e0d1c6a3867521371c14892828a908f0ec46a983ad1a9e001c00783ab22da356c16f87210202120c03588010ffe426c454887f108e116438286690cea351cb768d592c7216848b28d45246a5bbe93d8d48addb040439084b905be17ec6ab8423050a33aa8b6d0b905be213c449916c9117223c3f4888b24651f963f2807aadd7180c12056e98492106497d8d50adcf36e438e871f1aaa352c1788914adcb19d41d6849107ed029e0538210a353144c8d4816aadc7180c2fd8e7eadc327d44fd856514055b7e19c8fb32dbb01740b155f5945653b63728a509a471b8451045438ad215ac6444539a9da2de2298c5390a621d9a29ec53d0a863f12683cd071a46066c7014d078362341a820c0f720815786af095f4adb715243b356d9aad2476ab6bc7910a9d5b56b6a96d7154604e454e56d7826a04dc5c856d5944627b409d8a1c9bff06ac0cd8dfe88c75b546f284631aa95b56233845b1aa55b4e1b6829ca0a703ec8299600ada306540bb56cd894a5b32b67c7730eee092c13d56cdabbe) (q (ReplayFast.packedGroup 6 0x101c6a75771822e022c1099012ae4733ac06082e505d60b7c6a48d4d1a9608bc1158d431a7e35040ca839f2607351401f90a0873f0e7c92f50f78812353a3f2c0731b7203ac92282fb05e235246a38d4b011a092487b80f90fca4c0ab7bc2e908fe128c24b849d1ab235546a980fb2dee5bcaa1bc5a124990c1e1298d490496351401680272e461a5418394371aa15c8e1298d490496351428d8035005a009cbb68d510a4a14846ac8d571ede08cc8529723021d5dbe1298d490496351428d8035005a009c1728d5d2e1a3dbc6ac85251aa21a54bb6c4a508095c361728d5d05b2352c18390a4ad0b36e4b428d4d2e1a352406580c105ae1a940869045122a126c24a8d511aba354c33783b10f4633acb97c3471a7e066cb9747a384a61e8c997568585ba0bacb42570d85b20b94b42cd4b1aba043424d9044aceb19cc9bc548b893e3562997cd3f1a86425c08482ef1ab636e403882930cd21e3c9978ffb031606fc9d08429082e353c6aa8d51075a120c1f8888d1efe3ffc0bb81711a8214940888d59006e08b431796752e6d4d1e07f96cb26be22a4407532f9ab6014c02a940d00aa014c3228d3f1a86065c0408a148f47107c08682ef1ab636e41a2834d0f460a4c99780530c8a0cf4a068b2d0f3e2e143cc835b1aae06dc50a532f85de0a4c1a6810d00e2104c7fd817f02f65cdc01b849b0c5e1a623d1cd5b003e095c1258ffb0c8a198c0db8d570f461e645c2518b890600fcb8887eb11521f8444380fb265e357438e866f0972462c8118d53093e173c6ac532f894e35648cfc03f2e221f9c4168d4321df03ec0d59684a00301c41a287670772049c7a084f891e70eec04b807319ba1bec38e87211ab6352c344933924f6587cacd9242905f353c02690011aa2121c07f860311e620ac417904311525c4425c8ceb0e3a434620c8d5aa0033ad4446882d1a8623ce07f86031a6d21be6a180ff07da10b42128d571a9e590c30183ad10424d7c38b87211a9648bc4378d3f1d6a400469b486f9a86180c07f848310de19a41f8888d105a425c3fe486fad760d1ca454821875a03fc241806b114622a481483f10cd249ec6a4808d05ca425c400481da2da1c746a58109103a01549d08ffa903b353c1d6970c8c03356c2ff88928a4f128404b82ff01d608ac6a090ef2e55148e99c834919ba0d043b384251a9e0eb417d909b1a86225c6a983f1111a3dfc9a34119885235540358d43042e065c24180ff2eda351c1f68119111a148c406901110fa21bc415972706c20d74120823d1a920cbc2ff860104a6149c04580cd05d63574ab386930cd21a0c9828d530c7b0ec41f84527840620747a38871233e0e4c17592688a47350c10b806b02ee05c4292800b247e35640668093045a0b741758d4b1aba042486841199a8603fc2418197042e336c7bf882d10da05dc0b88fff048208f41ae85250a4e148c0888013023248fc30081ef0712356499782031aa62084412889711e61eb46ad866d0c7a1c8ca18576d848a0b9c141883b208e3dfc817800b02e15dae3db8d5caed31edc6a65767882e3542bb2d0b3107e2244290936caec7104c6aa5761884a353abafc40f1aa95d7620b8d56a1ef36e433986711aa243dc6ae573f8446019c985902f207e411cb9f530b80160034985575b85f642e46a353bf85ae0bbc6a38249272f0a2c40592eea25b1c849df5097842e5d6a802d7591a7d0c1e04686951aa201ac3418d5b01da035c06980d5019e4014675810b2e6e35546a18d4b09061c9416c82b1060e0c1410d88591ab222a4896935f1aad4016076803f00f61f844209005246a352a802c10d1aaa401424184871aa21a546ae50059a8604346aa80ed01ae034c01f8669011a4e5c6a8918b2e22146c3f3882d200a031c1718d4d068e34fc0ca85251ab2425c2f95577824a55da802c065200a235cbadcd3f04325d661a38d4ca72f350c0868d55007e5c44334825f0fc21fa43f58ffd11da22a43a18d470d2a1a246ae8d5b0e3a1abc9cb86452eab10246ab4743848e1d0a852c10919d6350c0868d5501da0354baa8d47214a5d5c14950a581da04246758d432eaa351c06a90a51aa25d6414950a59a8604246758195042e0234032810d1aaa03b406b80d321321494841851b1ab21f843f5904311ae22a4b9382e51a9a35748908717214a17cabacc0ed021233ac0868d551a865d546a3825504ae00d40ca80d719ba10142988d572106180c3f3882d1a6d5d5e66e8481090612146a98d511ab214f4b0f5755842e0b84846575399ba04a4ab8803105f61a3414950c19ab61c9418084ab021e020c20b8d570c0606bc86057518a8a3562401c48510055d3e0768d550216103cb7fcd4319d6355c0d6908e8e0b3d2c38284871aa91c1616f85f71e96355439084b92dfe1c12ba6c2330d965d2e2d785f4ae930ddc14b8cdd06820d243b3868f24f55d1e8468d46ae8b350c0858d550212352c0418419082e356c6ab87250332180c860ca192182284aba1c013002a05cc405828aae8322344478f7f1fc605ccb9fc01105155cf604b8db91aa6356c2158d552e77106444b8d50ae7319a433987150e5e356ab9bc06d021203aab9ac08b018a00046a0839321ce5cce1b181ef03c942f603a81bb1fd606040e2818b021a3554076934b0812354485e9022a69704346aa8d4301da) (ReplayFast.packedGroup 6 0x104c20f8d571aa2353c33983ad2c321f8c247883f1ab2224411883f30a4234fa845c673211543de0fb842b19d541de1188d3e83ef07dc6ad90771a9a08cc6ac9089045e34fc115923f1a8603dc20e84111a9e35440209371265541de0fb8d5b0232351c10982e720ee34fc11482311a8235646a1808b01ee5c8c994882721ed4ca608c8d4700d2084c46b848f260710446a850f7848217f42138d56a0ef04646a382e70426350c07b908ca0070af483b41f783ee14e607b8d4283ef14e408c8d470426400c6a886732c320b9c6a690892f0607da801d723200542261179778a007400c6a9808f103a356429c89bf1aae422483e90f6a113023c08c8d470fc2410c40292651a9a08bc1158d3f1ffe35024dfc1191a8e20746ac908f0fc2410c40292651a9a08bc1158d3f1a82147c91f89bea00704646a385390426103c2038d4f008220bc6ae88851d6b0b84b954885aefa04646a380690426400c0458d4104523fba417c2e92d8514e64178d5d018620746ac848f1aa214e43f0908f081e5df240ec1191a8e084c11882331a7e20746a6482f8186032c08c8d470426124c8938d5904623fba3f1c0cb0232351c33982888a733ff406581191a8e14e433482888a73201442080c30232351c10987e31a9a14e46ac82311a7e20768448d428fc708bc11582331a8634fc91f8d59121a122c28d961f1aa514e606180cb0232351c109848b1aa6103c7f782291a821b2c6a482492da50e7e07e8d4283ef084c117822b046634fc91f93291ab1067616f9776830708bc1158d432ef634fa07cc0f905ba58cc1c982af056235241b18f568233034c0728119045e08a41188d4d1a8208246ac8d43030633ac0c3817f1ff6007c0298293067e0e7c33480d31ff601546a78053035e355c2148417085a35546a88d5b281a120c2ff83ad0c8a2de4a188b69152a2cb42c1872303ea07dca118b5c8307350c0d581831a8603dc83f87e7105a04646a182311ab2084c0c3817f141e173c12041838232039406f80d919ba00fc0208d451a9e092c149878f068a060c91e4119833a34fc6a181192f123ad208cc1191aa21f8c40e41199ab6350c08c8d5d1a7e084c0738539265e352c07e82df0e3e065c41781770612215c406481d9d6a356c6a181191aba34fc1098491103a4cbc6a580fd05be20bc442481d82323574069801f04963fec0df8429103a355275aceb51a7d0c1e3448292833b34fc1098ceb2e46350c07b83071aae4c0c0ce97839efe1f9c8475369a5ea351208cc1190fc65e0a78dc19b19d51f8e69f8731832e350a08ccd3f01a6007c12b824b0e623fec0c581bf1d6a15fc21181191ab6198c3228b688e63350c6758d3f032a0c1c78d8d56873f5e0cbb5430799d603dc0ca839f1aba5e0c12582531a8a352401f907f0fc21fa44028857060e35343f193692f090c1e109822b060e48fc0b9439f99d6065407b8213224e5e2c0008003007e404c6a282df05ca1cc46a5839f1a915e2e0ca80f704265e2c83f800b24ed5e2eb918065042603dc85090031a820bac1158d4ca60733ac0728d572efa147c2908d591aa208b4bc58d411a86356c07b92f526055e4601f8d44905f065c0b6851b01a604646ab81bf0a423fec6a8805300aa104cb668d451aaa20bc6ae411982da039420b8d510a4a35641198d4d2b6e04646a2824b24e610b4bc19418af1b203c44883f4af130664b894eb59a8610b421284190856355c6a78d511aaa5b2c7c08eb4af0f0c546a5578381ca0a4c3418d5b2bbe354433480d32f065e1cbc48ceb2f165e346ac578f9f0205dabc6c48f1a8603dc8bd908f1a9e1f9c20d882d21de3552bc5c231046634fc3f18d42af13356c7fd842300a650343228a14af0f356c0bf8d3f2f1214946ac82331a865e1c3f1578981ca05fc69f82930cd2084c0bb880f1efe22443f3978919d601f400383f2af1305fcbc3d32f22195e0e07282932bbe354433482131aae5e0c0bf8d3f0a4205dc4078f7f11221f9c1f9936d07ea001c6a7848300fa355420f8ceaaf07577c6a880e505261a0c6ad8d570cd2034cbc397831ab208c469f8d430fc61484b658ffb101e0154448936d1a9d5e0eaef8d51091e1474bc18a0f030e34fabc3cd57045e08cc69f854d1ab2147c5074f1b99d6084c1258d45007e3c6c6a6822f045608cc6a18d3f247e356407b851f20fe3fb40b94f1b9a86094c6a4838d19d6092c6a2803f01ee41fc3f387e9105a215c9b48d4b2f0e3c6c6ac8d5b04621f8c69f5787842617f412057859ab63c6c6a557838a3e084c07282932bbe19a46a881772f03203c4489014aeff06bc6a1577d9aae06b46a15779833634fab91c1ab1a85449e24884872ebe354280ac52507e93c6e0698683228649ec8934885a63a4054046800f1a920fdc334927a8fc75c8c6ae8ceb01ee084c3988d45007e428483f8d410fc21f8c1168805110a3564b6881710a36149428f80131aa2355c34a84092c3e103c6a78d531e363552398d7231aba33ac07b8d4d2ef23544398908f1ab21f8411688052ef742546a0572399d603dcb918d41045a5c5c6a657798d2a5dd693a83a28e6303dc10980d301ca1494247807921320bac16e82e31aaa35746a58d490e625dc615e8314ae475c8cbba8d5109225dc2bbac1172e465dc424397751aa95dde38f8308aeeb084c67592792ee7))))) (q (q (q (ReplayFast.packedGroup 6 0x35441d6848300d6025c4428011093e19ec6ae8d430d2201b40849737208a403c1788d471a92353433a82192d265c9a348c097093e19ec6ae8d431aa2353c255801119ba33ac21986910cd219d46a3927505de411499c8d4500c649ec1498d49006200d48529437078634fa348c483110a06ac8bd467b893e35446a784ab00220bccb9b84330862350c3978011093e0bccb9b8ceb0906221466e86910cd245ec0c581951a7e01bc83a801d0066049c33d957a8d23010424188850d9644846a48d4d011a08641718284897723344488d4f0c06221425d8d5100d6120c9af83ad22561c5c39083f10a3a35743348d590d9644846a48d4d011a0864b9888270ff912ee301888509763564242821b1f0a224c25a87211ab611646ae85530d021654b0f851b0bb512ee6a786030976106445e8ceb1aba01040d687212d9112ee1dd80730c06155c44284ab19ba356c21c8725112612ec24384591aba1b1c2a986af0b42351402988eb2eda1a441df824f063a5882475c05300e63374acd48bd8c0622142558073060210642058ceb1a9e06b483e87e70fd620b44548859012e5bd41204859910a12ac6a98463090212d2357c4ab00e60c0412f86af0832102c6a78859012a025cb4c82cd08ee118c4dc485989560c0442c46af895601cc1808d5b1b721abc42cd6f511791abe6ad8db904be01cc2068d4f0c8a1abc6a690c11edd1abe3928603110a12ac497885310aa2164475882d11521abc69b84bb0cd234fcb3c8462917b33ac0d6807e908f129400882f32e6e36e4868484585e64142421c0f7035a41fa40ec83f1ffa22443f083f1000e01f22b7c49100d60b94046829a8adb221403584251a86353c10d902c853722146a1821b1fe643ba14bc2ef062a0abc37d933907da337424f85271aa6408c4449031112a15b4343856f1a920b94493904905360d8c1c881cd1a9a350414b96648adf127c6a9902311221fac44282bd21c235122b6d27b05263524121829985ca0a62293c885002219a42938ceb0ada351c177927524f64b8c14983151a8a35242538243055e00fc6ae82e5108a0a622b6c52719d619a4241888500d6004433a8d5d094e0bcc8908d4d0ada403c0758d49012609244218d408adb0b9c0378d3f04464232293c0111a865cf444b8d53093e4114b9b8d4705e619d46ae41f7a63a0fba0c1c01105ae0b7cb9b8d4a82333f8c803401183ee35544428011090a356408c881d19d504662938d512eba07dc6aa8011090a35641188d3f1a8608b491f8885018b180c0cc9626802307dc6aa88850232351c10988471a86060c67580c500223534117822b046634fc6a0923f1ab217fc0cb90891aae147c88787fb02e607d4174880f115222f47c284b50ade15b436e8dc10ef65482844c18319d6149cbb3401183ee35544428847030633ac0628d430a4e354408c8d4700d2084c17380cd105a004469f82311ab217fc12084172efe355a008c1191a8e01a40fb8d55110a031410982e7205e411c2938d510516004420b901320ef06646ab40c583ee355444285271aa204646a3808b018a3504114822b045a34fc6a68d592e7e147cbae41839a8607dc6aa88850306022c000800b1a8208a41158d3f1a9a06549b89166830707dc6aa8885108e04646a3821303061fda75ad09f211d26fe2058d4e910b03fc6a148478cd2149c6a881f71aaa04646a3884719d6350c20c840d082e356c6a78d570ce2180c6ae87e30a4e35440fb8d550232351c0348213110a587c28d89bf019a235c464889f096a11642a985950bd2176c6ac49bf82323ad46a3488583ee35546a98463075e228425a4847908e04646a3818385ce353484497830305211e4238d572efa26fc0008884908f149c6a881191a8e084c20a84091ab6353c41780411aba0a143f1c08d011e35243658d528a4f07dc6aa81191a8e01a410980e701ca120c2938d3f045e08a41188d4d1a8235646a182e7011603fc3f18ceb10061c5c4238d5d260233f63348714908f07dc6aa87e319d604646a380690a4e34fc6a180ff090608a46a0808b042608bc6a682e7205e410c81497230cea41fc00383f08fc707dc6aa84830a4e34fc1148d410116084c08c8d4700d2350c07f822f1a9a0b9c81790290462356407380e510061c5c4238d570a3a0fd493586690e2a3572293c1f71aaa120c08c8d4700d2084c3f18d571a8603fc29385251ab208cc1168d4d1a8248fc173808b205e404c814819519d6211e21684231ab643fc6a7452783ee35546a180ff0906211c6a6822b1a82149c0cb8cfc8a4f149c0fb8d551a86211c6a682331ab217fc24180ff213233ac3f18d570232351c17482e11aba352421183f51a9e40a445184b50d96118a293c8471a9a07dc6aa8d43090603fc84c8ceb0232351c06980df0ce619d46ad8d5d112e354c0cb8526908f07dc6aa8d43090603fc84c8ceb0fc6355c08c8d4705ce5cfc33988468fc7350c0fb8d55042603fc3018199216e0a1e0cc96ca83ef41dc87b8d5b03ee33ac08c8d47050e34fc1178d4d21165912143d32903ee33ac83b87e31a9643dc6ad81191a8e05b40df90d71a8a09148458286a65307dc2148ceaa0ef20fc44890f71ab607dc67581191a8e10a4209841f1aae35446a7867326da147429090771ab11f8e87b8d5b03ee33ac6a181191a8e084c16d80fd0852) (ReplayFast.packedGroup 6 0x40846a38069024a049c0158025002203ac26a880111320ec4034801119ba110c2ca85470ece1b2484f45478a8e17d22a4d0492116048c6a0808b04fa087c8108d4700d200cc09281270056009400880eb09aa200444c8855102e044466e8d59216e354c2cb92f106da3524364876708860ec46a885492ed942de6a090b180d21b2c84fd54b1a91135666e84d51ab2123c2458d511aa65db436396da89ab004466e90991aa2120c6aa84d50912354a26ac71509aa1b1c3b385470be542662a2976c90ab412484581231a82087c8108d4700d2022c093812504fa0094015801119ba1f9c066847f01d642646ac8855090612046a88d530a8a0efcb0f4855a0921f9c0918d41043e022c13e90211a8e01a484580cd00560094008847f01d642646ac8855107635548638d4b06121c5cba78d510912354c38a8669200e5caa84cc485091e5d3c6a8508b804a00ac00880ed110a03ac24d8d54a093009401580111aba4124076888501d6355424c9716a09335740918d41043e40846a38069011609f482490510ffe40bc7f190292116146c8498d510cea0fdc00a828aa1271514b8b508bae2e40846a3806902463504045827d043e414481790290ffe3f8c019914f1aa2422633a9122a0a304940918493092212346ac8d511aa63e2cb0f50498f1e049c0928cdd205b18b43b35021824e049466e834d0ece18b42914fd98ffe23ce43e90e48d2f1a3c34b8766864f215c0ce42e38e6205c213ec2e31aba09f46a88327019604440088cdd064a23cc334868d0e221104ab8812709ee34fc2fa8d592f0225ca479c32705ae148e018829285c70c9c16b80310df60bac1728d4d1a920b8c149917f0dda0e5415642e385ca352436682df1a960bac6a686fb04fa354419380cb018e030416b811100620d1c1a48d3f052619a434c82e319d610ac2918d5485c7066c8bd81711a9e3dfc9ad87e72106351213ec32719ba09f46a988f31aba0bac1718d4c91e700cc34a86c7064a3f62171c02b05ae004416f8d4b122a355413e8d53093a0b946a486cd03060c9c06580c70182044400e8cdd064a0d1c1a487671a7e369427b81710aa6203c47984592a6d09f619382d7006210ec19282e31a9a0d1c13e90211aba0b946a48f990dda45fc149502180661a54bb684f32ea604b2171c325064e00cc66e82eb05c635746a486950d923f66ab8976c84fb0d8c19380c702220d1c69f827d19d6350c0cb8171100e204c7ec84a5094635746ac82e525e235241bb8d409fb30b5c012802b00225d14075427d864e0d1c69f80c705ae0444012802b0022066c0b88f7f0fce09f46aa84972e9e03aa13ec0c7064e0d1c69f8111033605c47bf87e723be10ec018827d1f03577c6ae427d803a00c437d82e52386352415388bd04fa5e42466c1791f02275240ad1891a7d110634695b2864f351c1708d4905ce35348108377006600ac012801d064e3f641748d5d0062004466e86c90882356440a84f3278e151c0964815ae9a13dc2fa44419a8e0b846a482e91aba1b2c6a982e71a9a40841bb8d4106c60b6c6a5801100560b5c7ec973719d600946a188cd1aaa032c088859725e2205440d90431132110c22080070762494c6a884091086355a810cd4705b6352c008802b05ae3f641738d4d004a03ac1708d4900620c3c7cc4fd9804a351c4668d5505c235241738d4d05d23574060811119ba129c6ac83251a861b242ff9579069658a469f48cd85d23574008849b2161176e2fd8485110a22a446684b508b2154c2ca96f90bb5231e67585fb090a22147ec8d4b205a356c2058d4f20fa5be43f087eb118e22a42ed90210b2a11642a9502d910a423c24e8485110a1fac45484b90e2e1c742f78d5c9fb333ac2fd8485110a3f646a7840b1ab6423c84988929fb333ac03285fb090a2214020907d1fb25af48218d4d2df21c84b939003ae5635727ecc49d008217ec24296bd0e2e1c848858d5c8a63019403985fb090a221466e88d7113e408442c8459012e0eec24e85530b2a53ac28d84050a6219f400e84f72af514c603285fb110a004481794eb2086147c83e8d3f0316062212acd3719ba14f46ac825504ae14c46ab85fb1aba094c6a482e5011a121c442840b0832353c67580651142490c2778fc50a9234fc92782251fb241f2450c4870956354c2318859075e228269bc035080a587cbb68d531aba34dc6a3825304ae1b5a7f9c225044e401269bc08f0946356423f888500d20ba469b8d5b0e3a350c10d88029b8319c4174828b107e22a4b7b4d37882a10642058d5719d6353c92985fb00824be24ecc6c32c82356a475c2e90a4a19d49cb48c980ce01a4b928d3e9043121c248848d1aaa35446a980971229004e1118067110a065441088bd0fc2410c44388052da205c428d800b00261ff46ae96cd1aa2120c48097270cd25bba45ec88520fd20861118067110a00040038003007e05c46a2880f202249d444886691202354434a8d5d0ffb121c175902e8faf01a4124808d110a456c8598d41208e4994b938d59044634fc0919323211d1abe8a58d488d230bb4801456d9aa215b433a8d4710421bf47c2456d8bfe086c2e38d51075a120c44284ab00220fc444690291192228c7c2871d1ab610b46ab86110a3a176c38087b70b2a15b43eb8d4d011a27646a08d490a9a0ddc0f6467b9a9e)) (q (ReplayFast.packedGroup 6 0x2bd614e8d510922049469f821d04fa022c033880111221ffc7f188f32112351a479c03111e62bd41cf93371a952bd60e38af51f160bd417d8d49119635327c5c8f30a452bd614e8d51024a0094015801108fe12442478d5d1ab20bf40758325025a13dc2798fa891e7071c14e8d51024a0094015801111e60bec57a8325025a13dc27982e308fe123c0758fa91ab10b8e09282e28e631cc48094af58cd226fe14e8d51024a34fc088802500560044076888501d6355424c84951ab246246a948f3824a071cade832506a5232e0928d3f0116087413e80671fb10b8e69f821d0116019c13e8111019b03347bf82e290b3125c6aa4855825204ac34b481990ae588a2a3c7170e4244846ae44bb8082221482984b71aa61164975429d824a34fc033827d02220a7423f84a3093a125c2528d591aa635546ae8225011e2214400903f1152147c6ab8409082a353c6ad871d2c010a7609285471efe1f9c25d8ceb1032351c14e8d4b1062493c20491831a9d20c61cf908e89ab102c6ad429d8062004414e82ef1042135240cc4bb19d6151c7bf87e7101a3f8c13e87f71032352c061829c8977151c40788a90056104c20684171a8635546a78d570c06216425d8d4b053a211c418481984fa202e3d2807a8fef46043d2c0050505151e0928d3f0a8e1c1610b8d428a8f049469f811102e2151c78d46c7a2ae40322a3c41720ee350a14ec1251a7e019c13e81110066151c17982ef05e20bb46ae8d471a9a3524111808d053a40bc4428d55081e10446ad8671200e3f8c209880d19d6493c8b346859016401a2a3c1251a7e09f4088802500560044075973701da33ac6a18195042e05c48098f7f00021e9226acd5d0d2a0a4a14ed011208e05e48819006839b23cc40c4125839a04946ae82fd1a8e0be46a490b3039a04946ae82fd1a8e048c6a082ff1a9a0be46a4836d049209f484c4125839a0a746a582ed05de35246a384d5106e04943349006824b135441b81cd053a352c1778d4705da352409289231aa104960e6829d1a96048c1788d4d024a03a401984051f165c5a26ac1231a82073414e8d4b05e235341768d4906da0bbc6a3824904fa215214ec1cd053a351c17d949c853b0e7c26a81cd02463504045827d053a3564249854719d61a146a886c70ce24342363c39f227e352417b93491a991a1685c86b11aa9151e26a81231a82022c13e85471aa219d4806454789aa048c6a0808b04fa0a144178041137e356a14ec29d090e449c24890511aaa355c6a88669080e104c2088d4f19d6356c38f91832e1e1fa214ec069073e13540e681231a82022c093812504fa00cc3ff88571fc60a746a6854719d6350c497871f0e425c2c6ad454789aa048c6a0808b04fa073407480330a8e354433a93488a8f151420286690fed0a761cf80e901aa0bdc4658d491ab60924b7492fb19d60a746a844d582465bb214ec01119ba1f942a28d5b0d0a10120e6cd4309aa35440e68d5d005600940088af501d603b40918d41042a0a742a38493090e20846ac8d551a96151438290a309a649c214ec4d51aa20a746a981cd1aba40846a381231a82022c092827d0cd219c4b0f8d5b0a763e2c20584110832355c6ac8d4f1aaa14c467545478246350410a808b04fa00ac012801115ea03ac07690211a8e01a440088a909aa354414e8d53039a357409285470cd219c437e961f1ab63e2c2088d591f0a35522a3d0211a8e048c6a0808b04fa00ac012801115ea03ac076900c89ab07346ae802b004a004457a80eb01da40846a381231a8209f433a8491216d0a760c2829d1aa207346ae848d087600ac012801115ea03ac07690211a8e048c6a0812704fa00cc202866921625d2c6ac429d839a35748108d470cea43820e6c02b004a004457a80eb01da151c6a690211a8e01a40918d410116049c092827d006633743638d5321de43dc26a87670d9235240c28249216620dc8239031112a40bc14e81cd209143de2a3834b1a9943be66e8125024e151c6a686c71aa619a41df90e11aa11b1e363834b0ecd4386015802500222bd407580ed2042351c0918d4104fa122485bd1652c3142c604582212019412631684432eda0ec46a84af5a09240840918127110a422c6aa8499092a16c457a909f8a7233aa57acd41110a355424a8d53093235642cb84971aba082457a842b0d392bd66a18d47110a355424b8d510cea2bd411d84bf197541260918d4122ca11fc8108d4700d2048c6a0808b04fa1ffc81788011fc640a444c85491aba412424e8d510cea5c1423f83f0a093048c6a0808b04fa11fc8108d4700d2200444c85491aa6357423f808b04fa01a44008899205e410c81490490b2e35642518d510cea18f2824c47f08860ec41d78d511a9e103420496fe92575df4847454988fe129425384a11aa235642a48d528a8f40846a3806902463504045827d043e4124845854708fe129425384a1100235446ac8d53113215262cb892a8a8f412484581231a82087c8108d470116049c092827d002233742a48669077e354484f8d490a8e1b2c6ac8d53091e165c990509f84fa09241b69007213320dc42ad0310539151e36486cb0ece16bc2a345498056009400880eb2092422c0918d412042351c0938125006613542a490b11aa5152601990490a9242646a8908b02463504045827d043e) (q (ReplayFast.packedGroup 6 0x736001807c82f3004407688851aaa36e41cf8d4b108a357448a80eb1aa2125491983b11aa505be17783471a7e066c0b78d51052619a400883ad02f23574410853922f505e6334807100221a0c6ad81791b7204646aa4179910a120cb97416f85de0d1c69f834105261e3c334807100f2004466e95df060e0ef434b8d5d1ab64cbc4108db92dce33ac48a80370336355401c8885117a42843f487eb1a8223b4454915f096e355c22c84091a9e118c24e85a708ad04a6b988d428233043442240cd99d6030c06480cb0232049400880cd05e6431a092c0971b72354c6ad8489260504660389746819b350c6758d4b019a065406180c908fe004407581191a8e04946a681290bee1834b1382411aae000c4159043108504a66a18ceb019a032423f801119ba17cc2f881290a361e442ca84ef247e3504b688807101a204c43e885703a643941b18d49212258ea094c47f2682354c2448d510d2a134c38a41259a8633ac08c8d4708fe004406680eb024a04a49a08d530912354434a84d3221504a6008847f0be6146c0ca80c300f248fc4868f7f06820d243f39714824b00447a5411981860324065908c819b0bf44848d4680f300cc14e8d51039a350403c847f091e12242418d591aa635542d28457098a4d0203cc0cd0252356403c8d5d0fc60fdc29181251a7e09f4088816e80f30a746a880791a8e19d40948d59019a0fdc29181251a7e09f438282e2819b148c03c8d47053a35440928d3f04fa033408c85ed1aba19d4b9f8d4d05e20bdc6a58d492eb6401c6aa883f112249b4b728d5308da353a08cc52300f2351c14e8d51024a34fc08880bf073e352c17982ed02f235746a4880d0cea04622f6c523024a34fc13e811105fe0be46a68d49044642fa066c523025235640e68d41024a34fc13e81110b4a354c04780cd0bda357417f8d4d044640fa2f6c1cd1a8204a46ac85a51aa6165429180791a8e0a746a886752159033629181291ab2049469f8111017e05e440388950199148e03c8d470252356414e8d51024a34fc008851b0a42355c2918885073e0fdc6aa8d4b01d2183417982ed0bda35746a48675200e4c5c0664523824a34fc38281251a7e146c13e81110a4635743f187308a93202c2168cea8a47148c03c8d47053a35440928d3f00ce09f433a8549205e1a168149047224515260948d59039a3504012802b0022023c6a9849f0b4a3ea40754523825235640e68d41002203a4291808f1aa616942fa452380f2351c0928d3f00ce09f481790470a46357417c95748a470a746a8827d0cea0a2203cc1291ab201e417a8d49011a09f41778d4b073e049469f806705f6353411188011132033407481110022350c2a4851b0be903360e68d41053a35442ca85a5124e354a03cc1291ab2049469f827d02220fdc06680791aba1f8c0b7c705207d01e60668079053a35440928d3f02221b3467585230cd20fd44468f7f033605d2066c079024a34fc34280cd1aba1b3478d40cd824a34fc342816f025235641fb806704fa04443f180cc8d0b01e40948d5907ee049469f827d02221a146758d43042e1b346ae87e320251b360e68d4102560a746a8812500660074012802b00623374149957b0cfe356c997916d1a951a160928d3f0a3601e40948d5907ee09f408886850e0a402a342c1291ab207346a080330022023c0008d5320fe127c2d284570fd617b422c88a9214d01e60948d5907ee07346a0829d1aa2049469f827d0222009401580111aaa12646a180eb042e042c675819500f2146c2908d570c1a17b42d28d53011e402a03cc29d1aa209f403c43f7804a00ac00880ed110a03ac24c8d5482530fdc6a3868505f6049469f8225053a354429281cd1a8204ac094827d022233743fc903f011a023c6a48d530d9a0d243b347f980621fe2342c3f71a8e00c4342839f1a960bbc3fcc9bf0cd20a4a342cd4d053a354408881251a7e0894292827d207e1f8cbb543f787ee352c14e8d510ff2357433a8685024a34fc112852504fa04444df930b207d1a1614e8d51024a34fc08882ed1a921a144b947f98fc6350c1fb8d4b05e6422c0928d3f044a0a746a8852504fa04442a443f7824a34fc112829d1aa2149413e8111073e350c1fb8d5d0fc615260cb87fa87ef0e7c0928d3f044a0a746a8852504fa0db633a82e3a336585c1fb41cd8a9235343fc8d4b039a23cc6a38125053a354469f836d0ff2352c1cf82e28a931fe42a48d4a8ff323ac6ae88f31a8e049469f821d04fa00ac00882f321161fe4b9b908d19d51fe64758d5d024a34fc10e808b053a3544033827d08fe128425388011aa6356444883b10a4a0fba1b6d09b06d915260e6839f11d635744798d47024a34fc10e808b053a3544033827d004a00ac00889230ff224a446588950a3614946a48d590a9203ac3658d530762110c2ca8fa892470a746a881251a7e0094015801108fe120c0758d5502160db667589091a8507361cf88eb1aba04940e395bd1a7e087414e8d510222004407482ff05f235346a4836d039a232c0e9848f090616546ac8d550bea413c279904a91d723ac6a5839f15e923ae7c580e9053a35444798d470cea049469f821d0222004417682f11a92353412493bf06da23ac28d852112462bd46ac8d57106e22144098d552662074a7c5c29d1aa223cc6a38675137e) (ReplayFast.packedGroup 6 0xc0437d8d550e7e26944d08fda888706dc6ad871f06021bec6dc8d4305f637846aa873f212e232424384428ff306dc6ad871f060236e437d8d4300da0044249821b0f6e353417d80eb021623246aa873f088726947ed4309836e356c6dc81831a860c246ac821b088635343fd8d4b073e1c7c3fc892e8ff70c246ac8d430436124c0db8d5b1b72060c03680110212403c6a4913f110a5d8a221c493036e356c6dc8d43002244746a582f12e6d0c260db8d5b1b72060c6a180110612032410c82151a9a3504b73887e861306dc6ad8db90306110c6a5839f0e3e0c243fcc069036e356c6dc806d00f2214c427904723320a2c97e8d53048635141dd8053006d110e0db8d5b1b72060c03680110212403cb9b8d4905e23534803883b20f220dc44a8079002220e41c98d4106c63f2c2ca85a51aa61234b8384428fc73fdc0c44309873e0c22342c2db090619cc4498685114506de3f187f91a9658d40db8d3f085635546a188852e261cb6241821703321484396800f2d711cb60cc872c8ff3350cb9e87fb0ff235723fdc42b1aaa350c00888470fee354444b8d528ff310946a7842b1aaa350c20c8d510ada225c6ac867b1aa506de0db970a87870e7c12041b7836e350c1e1821b1ab215146a888971392354a1e1c1b70786352c21287fb0ff235642a2867a8ff7350cb9d8d528ff30f0c6a58d432e7a00443fb8d5d083210946a7856d1a851fde25082f32e6d06de03c8011031206dc6ab8419085635446aa87310fee3564308851d16cd1fde2158d55083235446a188971aa61f9c1e18d4b084a19ea3f3cd43043608544788d5887870f0c3f1c4191aa11cc66a180790bfe180cb908d5887875d842168d43112e354c241806b2c6a22146ab8603035e0f0c1208d471056209cb8488d71aba0234b9543c3ac6a350c6ab88971aa60eb4241806b110a06bc3968d3f078635144378d5d0d0649ec84b96251a911cb610b852103ed0f0e03c806d012e014c1258037078233741e14601890643f22a4cd43090612842538d531ab2225c30043ef9aa2351c16d806b110a11fc85c8d5d0942129c6a98d59011e0ec4b7c96190ffe235c81786731fc61f848148d5b07de14742a48d568d9b35742508d53094e3564047806b110a11fc12582531a8a352416c96f91fb91a2e6a58725073e0a4c12582531a8a21446a442558a7a3564242888524ea351401f868b094a12746ae8d5304aa356c38e807b20a61fac6a788a9097217ecbaa425584aa0c1a345c5db00224b8a29ec011094614f417785db25c514f634584a319ba352c36684050a36151429e8d3f249e20c43f0880505260bec0bb82231a991b36442803507560ecc1dd8d4f1aa61204ab38d5d0e425b1a345c4a3081214d46a784052c3e1054020802f1aa6356c3068d4b0e4a414a306c0110bb641122e6c1ab212e03dc03280790022524c6a582ef2e5220842e68d5d1aaa01fc2418481090a355c6a88d531ab21a5429a961e8b9b0434008847f024a411203acd491a960e8c16c808d0356425c1cf807500f20d1c1a483411a7e06ec80e85cd12825c522e6c47f00221f843f38805105a05dc120851b0bee17342f98d588bdb49cc6a245db9a8606ac93a8d45007e350c0868d5500ca03b406a909720fe410c149927b2eae3524b9390a520090bde17b87e710da06c483642f781da0bda2a3c2db2086411c3fb44d59126135229cc4ab05b60e7c032866922ae235c34584871ab61a046ae44bb9a9e0104255855700ea151c8298d5308721fac454855705b60e7cb0f840b0a36353c2ed8d590a8a34fc2918d4d0a8e21e4064821d09763502291cd3f04463fba1fbc6270cc9073601f82df073e45e403d8d470fc201c4420801105be48d48bc8d4913ba351a03ecd5b0e5a126c03e8d470a46073203ecd5b084e10ac0e28d4300fa352c675839f1aae06c484787e11ffa221c1fb841d1a9e10446a883ad0e5a126c25580790022242469f806f0312146c85983ef1a92032409282db03560e7c37d8cdb0a72353c020934521ce1f9c3f4882d10da215c120835d06060c242df83890dbe4a5229cc2db03560e7c8aa8d45049a01e4030958f006e354c1d98d51091233f4474452381aa1a0c38a43f7873e0be417e8d491a8e42cc7fe87e1085633ac17bc1b1211d0a768928cea839b00440bcc2fd0d064b8a03ecd5b02f21a046a886831a8e10ac6758669084e10746ab8d4f00820eb400881b126ce01f469f87e100de221c08c812507e105e624d8d5b0e5a17ba061c3472ed102fe6dc839f1a9622146aa801100ea074c48a8d510186030469f9779017e14946ac90c700e2351c339881d051102febbc8d3f1b720e7c6a588851aaa004403a81d3122a354406180bf018205e46ac90c700e2351c33997432e820fc20bcd7791a7e36e41cf8d4b110a3554008807503a624546a880c3039a05e480a80710ce6351a0e6c88d11223dfc3f581cd2655074e675839f1a9622146aa80c300f2004417982ef05da35746a38d490ce2401c41f889103a63544919926b103a0eb428d818b1a9e062420d924e83a733ac1cf8d4b05de351c1798d5d0ce20bb46a490071ffa1f841788d4d110a35540e9827d031601f4020977284fb01e400890930311074e69f839f1a960bbc6a382f31aba19c41768d49200e3ff43f0883b1efe0bc46a6819b22ce)))) (q (q (ReplayFast.packedGroup 6 0x1f84847818b04fa34fc9278223224e1b1a05fc1b7000635746dc86a50022411423f84011aa25a741238d55092a1264b428d531ab2060c675808f1fe61f4c06180be848f060c6758db900f2337444283091a8a092c3c7923d1a9e180402088910fd65c420dbcdb9030633ac00882471a8e183417792751a8a06dc1848d51122a09546aa44179f8a0a4a184c18319d600fc8c78d53092a09fe8c58d54848f000c6ae8db9030633ac00882e90442403c0758d4903a60bc48038d4d1ffa1f841238d5109224c02123c18319d6423c03d818b008209f46a78409249d08861748db9030633ac00880e908fe06dc9808d51122a128c24e8d551ab2354c38e96f31b82088411382491a8235346a4837724be09146a241b78306427a001cdb9030633ac008811905e63554075888508fe12942508d511aa6408c4478fe30006463c01f8d4524ea06dc6a34003802236e408c8d55030633ac2508d53094a354481188910fd6223c7f184a71ab211fc44281b71a8e1a4c03d818319d601e466e8003008200fc6a78d45049648f41a28814836f060cb3a8cea83070c2433484430306105c6a5418388860c2433482471aa2060c6ae81b71ab636e46a1806d00f200441cf84b91aaa126c20f80eb1a9e0b5c17e82f905fe0eb46a38d491a9a10a40468249200e08646ab827f107e5d944488d3f07e6146c3f144b988860c2433482471aa2060c6ae81b71ab636e4036801109061c9425c82fd01d612842a48d53114615b61d896928887110c6a381b71ab604246a5810b1aaa1c941238d510906350c2b68d3f0e62224c4538857125e5d622b6c4431a8e06dc6ad81091a96042c6aa8725048e354424180ed061219a40358d4300da01e410b856d1126228c453889f2052215c1f8860107ea24bc00783b11a9e353446b8d5300aa5dbcac7456d8612060c6ae84431a8e1a340858d550212352c07680d70cd2091c6a881b71ab6350c0088cdd0bee17fc6ac856d05ba35349b2834125ba17ca2b6c217090601ac2b6888711ae003c1f8456d8e4a40f2221c2471aa206dc6ad810b1aaa120c0848d4b01da0c243348d4305b615b43424309848e35440db8d5b1a860c246a38673088603b4084810b1a96355434282db090615b63988d7d2c31110e1238d51036e356c1848d470ce6060c6ae8db91a8601b400884430972352c08c82f30fee35540758d530906129c1d88d5907e23d9c7c244b99a8e091c0c18d5d036e356c6dc806d002212e4075849b07de355225cc1b71ab6091c6a88673030635746a182f905fe35246a690071f0624ba221c2471aa206dc6ad83091a8e19cc0c18d5d1b7201b400884171a961c946aa849b01d60bfc1d14417848e35440c18d5d036e356c6dc8d4300da004408c82f30fee35540758d53110a120c25383b11ab20fc410d85ff111a40a441688a3048212d40c5925300aa3fea184c1831aba06dc6ad8db91a8601b400882fd24f6559c93990971a92007c6a2830901d63fec24d818b1aaa5bac20b87170e4a5e1a20bcd430306357424d8d55094e35642ff888508fe229425c4309811a091c6a8806b036e356c07681090216352c6aa82d90562120ca8c4247836e060c6ae88471a96091c0858d552182350a14cd7511a7d091e0c18d5d094a06dc6ad8db900da00440758d430306357417f8d4d05f235244238d4b036e356c17e8d4708263554392892f10a6411c8594183836e356c6dc806d00f2060c338866f1a8e35442098d55110a121c38e82471a8a014c125803707560ecc1dd8d4f2d8e354a123c1b71ab6060c3378d510ce2351c334824701aa5c641494247836e356c0c186690cde35442098d550e3a121c44286711a8e49ec6a482e51b72350c008840d082e353c6ab860309722284453849d10ae41146a582b10609060e18481831aaa107c12382992c86351214cc1831aaa0c246a88491083e353c1d683f1111e3f8c1238d47021601b400886b11a960a648038d488533403c17682bd09820c52123c299133a0c246a88491036e356c0c18d55083e353c1d683f11122042c0358db91a86004493d8d4905ca425c400839f1a964114177927509820a4c123958d06290a6618481b71ab61bec6dc806d00f21a7414c8053049600dc317941885331bec0db83090d3a35442488d5b0306355420f8d4f075a0fc4814810b00d6350c0368011281a091c3d189dd1a9613041cf871f134a425c16f902e848f06dc6ad81831aaa107c3228d45061235442488d4f075a0fc44449031021636e40088d492e36091c82282ef09820c5415782988307060c6ab83091aa206dc6ad916d1a961c744428d430846353c300856d20523564451867b0885060e3fd899d061235440db8d5b0e3a2214248806b1b72350c9af88a3115240a41f883f5076214742908d531ab234fc3f3849f030620023fdc3091aa206dc6ad916d1a96042438e888509221bec6dc8d4300221a7482287fb1a9e108c6ab935f114640a41f883f507621474a458d528ff70c246a886fb036e1a746ad8db9002245b46a58109208a1c744428d430c0215b48148d591146127c221d6011aa50c2618481b71ab6125c6aa871d1a86128c6ac84971aaa17fc2008b87277a2dea184c1b71ab636e400883091a8e110c6a587f982124112221c3091a8e350c3fc8d590886353410c84131aaa121c0db8d5b0e3e) (q (ReplayFast.packedGroup 6 0xbe4075806f1a7e1c1449b8065205e0a1482387a4817f01ec6a3818319d6000cb818d5d07da0fbc05f8d4d05fe030c3828d3f229a024cb7640c380f6351c124808d0906060c675800305b60e7c0328fe4817f01ec6a38249011a120c0c18ceb00060b6c1cf80651fca120c0c18ceb000601ec6a382db073e01e400882231a7e0a0c41f8ffd0fc2460484780070316062428d915880f701ec17e8d5d000602fc6aa82f51a920b5c06d839f030633ac0618d45030633ac0bc90852e2105e61258071030633ac03c8039008200dc6a783d12bb902fe03d800305ea352404682fb1a9a0bf46ae82d7073e060c67580bf0e3e356c208841d1aa2353c2488041050a04a610c8d42817f0bd46a482fb1a9a0e7c05f8129109e588a094c08d073e060c6758065025102fe17e8d5d05ea35240c18ceb073e12446a88407017d030e01f82b1216902fe6a7918310321fa203dc071002201ec6aa90171aa6030c05f8d50818701ec6aa80710022125c0758db902f102fe03d8d5500e2000c0c18ceb002202fc6ac849901d636e403e8d5d039a3514b4f9272817f1224047807b1aaa01c4001839f030633ac05f807d1aba0b7c7f987d3050a19a401f85ec817f000c1cf818319d600446dc80eb09363574193888a80f701c40018301002201ec6ad8db901d61a2c6ad80bf0802354205fc00322da1c446ae407b800601ec6a880bf0cd21a0c6ae82df0e42030c1cf818319d65c4401c8007008200fc4808d4f1a8a223c32d824b10ae09e4157830481871c84241818319d60e7c3f087eb110e22a42e840bf80f635440018301030633ac00892731a8a00fcb8887e910ae5c7414986cd25c501ee001839f030633ac34492f50a7a35146ac803f090a01ec6ae8721017e10546ab407b8d12004425292e28007060c6758d4b0006356c06181a11aaa01ec6a382ef0d12095203dc1a11aaa352c061807300f6060c675801103a635141108d49200e3ff43f08245048e354c04b80eb05e60bc46ae8d4d090e1f5a123c1d31a8a08846a48d4b00f6401c7fe87e1048a06846aa80c300e6000c6ad818319d6004421d84810fae353417880eb133e19f434086d6848b0b8404681a11aaa352c061818319d6019423f84a305363562110c1a11aaa352c06180730006356c0c18ceb0022403c0db935b093a1c5c6a78d530082414a0e9c1a11aaa352c061807300f600440e987e11ffa1d0c97e8d491aba129480741d3830633ac01f97108343352c061800302f310446ad40c38006356c6a8817900fa35740618d47083a353c1d681a08187000c0bc807d0186004417792e32d3e41120d0c49120f62b541248d450d2235220bcc0c31aa201ec0088d550342354c0bc8d49201e060c675902311221fac442930f211d05e66a8807b030633ac6aa81a11aa6408c4478fe302f2401c6a34179852a068406180031ab6004499c81790dad06866aa80c30022025c8228d471aa201ec0d08d5d2e56120c0c18ceb110a0b8498041b785da5dc20d0c2e9030633ac4429178818701ec6a8818319d6030c6aa8885034212846a9902311221facb91908e834311fc6a8818319d601ec0618d55110a1f3c8c680031ab633746ae92fb1a8e06846a9849f1ab215bc6a481b7057a467c6a241b7858203a418a87350f69068623f8d5100f6060c67580c31aaa22148c687cf1aba4bec6a380031ab6337421d84a9052e1cd439987b48187000c03d80e901c603746ad818319d6004403e8737218e12546ae83151ab2354c0618041083a353a061c2af0186351c0db8d450d2223d46a440c383a61f8444381a1018634fa0e9c18319d64d146a141b787622b5208cc4ab08c60ebcb8887e1110210fa05fc5fb22925c4203dc0bf1a8e000c6ad801100f61cbc39b830d1aba355417486751aa201cc20a840b1aae353c08c80eb012e22843018d428233128c24e8d591aa6023c110407b817e351c0018d5b00f6450c18a8d5d05e20bb433a8d511a9235340018d5b030633ac2088d55090e074a03dc0bf1a8e19a40018d5b030633ac0328011061604646aa888500f63544039840b1a9e01040db8d49011a0b8412482211ab2128c0758093005e025c6a084051aa6151424083af1ff234fa110c40b1a9e10546ab818319d65be429841b78006356c2058073030601e400882bd201e018c1fc83ff1a6e3dea03dc003017e351c08c8d55110a19a46ad818319d601e400886750906149c6ae8d59036e27641108d490d960af46a98d45007e01ec3f0888713aa146c292851d1a7e355c2c88188844335640c18ceb00ca08820dbcd5509060abc0c18ceb00ca18dc0db8d45057a3524110c08d05c20a6a0e9c6af0fad06de122803f2e22099441987e88233356c03e8d5d0cea4c0a05fc6690006356c177927524f602fc6aa8737062a0b4c37b89d9084e3eea05fc6690006356c93d8d49002202fc6ae82ef25c606dc6a8818319d64ce42b78d590a4e127c88b40bfa2861bb4b5d4003830633ac0088db9000619a405f8d4700e2183493a8d45036e35443378d5d023209fa0dbc2ef030633ac12a8858817f000c6dc80110ce219cc6ae8d5105e643d2001c003030633ac05f806f1a7e066c0dd8956817f000c039807100de1a949bb4003800635746dc86a5030633ac00881b7017e351c34e82e90442403c0758d4903a60bc48038d4d1ffa) (ReplayFast.packedGroup 6 0x351c00a8ffd216635240028791000600346a1810d1aaa03540c18ceb19ba0c3c03e95952c76090c29982831aae031c03f407d80f6351c00a88771a860d8c1ca8d4d043225b203dc005002a21dc001800d1a8604340c18ceb19ba176c1a38345212e353403d836307260bac6ae869508821a0c299843680f7060c6758003001a350c1a38d4d0b9a35242ed828f061e565200ac7e10006350c076818319d606ac847400d830633ac6a5800d1a8e151c4158005002a35442a28d590a76355c6a5818319d6350c0d6821b0bfa0f0a00acd4b001a351c16d80050a3601ec3f088871ffa01f40d0828b002a0fca03ec183021e000a03dc18319d6352c0068d47000a146c00180ed00f6356429b892a80f70b6c24796f9000603b40c18ceb00ca0b8c0d0807b1aa90036002800301da033c0c18ceb00f21e441a2800d0fc25c8cb8a407ba15e0004b88400d818635440c18ceb1a9601e403e83471a9a0b74002851b000603b40328887001a356c17b8d5720ea35642478ff326f900361a280050f22146c66e807b0cd219fc00687670a7e356203dc877030633ac03c83471a9a0b7400180ed01aa01949398d45017e355c83a8d59091e3fccb1292671a92354c3db807a817f060c67581b1017d030e0c18ceb1a9601e41a38d4d068a00143c8800301da0354067853b0a8a355c6ac81b11fe65c543f082f710ee356c07c936880fb0604002400d891e221c1fa4005800603b406a80d1019e060c6758079002233740c4818b1fd600146a8800d1a9601f46a38347069a0d146a697150fc221dc0618d45049648f46a7917b0cd249ca061c18b030633ac05fc0f9212e350a03ec00d000a3544001818300fa0684087407d801a352c16d818319d600146a88079002206247f5800301da4c02006c0051aa201e400881891fd6062c00180ed030633ac0068d4d068e351c84787e11ffa4de400180d701aa02fa006c003000a354403c801103123fac06b80d5001a351c03e80bf8cea5ce46ae407d800603b40c18ceb05ce350c10c86c6801b000c6a18219030633ac0868d5500f200440c4818b01da01942ed8669217a354c889972d0fc2410c6ae88772e6a1ff2002c079002206247f5818b000603b40c18ceb00ca00142048d431a9e00346aa810f20fa4d2c3f090431aa621dc7fe961f0fce19a403e8d4d2c8a5cd46a387fd2e5a357203ec07900220624002818319d63fac0c5800308120034087934b1aa610546ad87e71a9e03b483e87e11ffa0d1c6a390b3105e400a03dc6cb1ab90036207800580f200440c481830389000e05f8d51001a000c25196fa8007003403e8d55017e3544039807b1a8e000c0c18ceb0022001469f8223043a08946a68d411ab249140498f6f1a9235743909024800b030c03e8d55024a02fc6a8800300f6351c16d818319d601e40088189031604a43f08ffd05060a2400286692c3e44146a981191a9d04a60c18ceb1062000a061c0bf1aa2100c0618d4d001a01f46aa8125017e3544039818319d6000c03d8d47073e00440948d3f043a08946a08d59012614d47b78d57249e35743f2908f1ab6102c25d41298a3601f46aa8125017e354403d8d4700060e7c0c18ceb0a7615146ab8d59036217ec46385471aa6228c25a84d524a5030e00680bf1aa2088c1138298801b01f46aa8125000601ec6a382db030633ac1cf81291a9e010406182850fc200347fe8282825305e46a48095024a02fc6a88073000601ec6a382db030633ac1cf8065002204a4817808f1aa6127407582f91aba06743349156833b02fc6a8807b1a8e102c4ce86711ab505e6092800300f6351c16d818319d60e7c032808d205e04a60c18ceb000601ec2a38d4681870104b88407d824a02fc6a88073000601ec6a382db030633ac1cf80650022125c0bc807d1b7203ac17c8d49011a04a48179043018504a60bc80bf1aa201cc24b801100fa36e407582ff025235320bccd5d017e3544001807b1a8e060c675839f0822151c6ad88530339049605f8d5100e6000c03d8d4705b6060c675839f002211fc0bc81cd0a46493c6a692451a92074c6aa81251aba101c6a7804120fe10443f08d5b1ffa19c480341d383a63564001807b1a8e0b6c1cf818319d605e40e685231a9a02fc6a88073090e12046ae8d53012e3dba092c1d31ab2000c03d8d4705b60e7c0c18ceb02f207342918d4d017e354403981251edd074e001807b1a8e0b6c1cf818319d605e40e685231a9a02fc6a8807300221214249848b1aaa35746a982ff202d073605f8d51039a3564242975e839b02fc6a884090a6a353cbaf818319d6010406480bf1aa2000c03d8d4709025c446a987e10a72587a0bcc0bf1aa201cc0c18ceb000601ec6a3807900223fac0c485451ab21214249848b1aaa35746a9901705f235248598ffd0fc2030e8c19772817f01e400880bf0192030c0bc851b1fd6062205fc07b1a8e02fc6aa81a100060b6c0c18ceb073e4c020d0c675034105e6061806f039a12240bc8d52839b02fc6aa800300f6351c16d839f05c60db40d0c67300fa35720bcc0bf1aaa004480b80bf1aaa000c03d8d4705b6060c675839f22f2357403e82f90ce63524803883f1ffa22443f083f3000e4602061c00300f6351c0c1829c817f0fb4001807b1a8e0b6c0c18ceb073e0044b8183ef0906357405f8d49012a))) (q (ReplayFast.packedGroup 6 0x340cf804107460bbc0848ffb003e0a4c3c783530642039c0f54041864a0d4c3c7803f015e00340cf834f2b6e09f40ea8248801b03dc01f91c100821e7c2c98775012e0d3c03882212b6e145c21183b507be0034abd824884ff09fc6d581a71a2109fe0c8819b1a05074e0e98f350e3e3b8a0e9c71d0e423bba07bc03f23b609fc1908325048e07ac073800c807f02bc04b8221069e047407b81d32382081c1d381ad0f621ebc9a0803f0f22476c8ee8fc50642154c1dd95a300be0a0201fc1d3015e03dc8e083a7035a0e8c3d787b1040e0474020879f0b26056c01f4265993e173c65d41d3823a074c1a74243a9c232f2057d1c1015e04741a7824303a707ac19083530f1e074a121c0af01ee01041a781ef040e0e8c1d382ef0f621f249a08265003e00e402e82930f1e0d4c12380d304260c5415782d3260a100c53382431b0624846924281881e11f2132c0af074e1ebc3d883a3040e0474020803f869e0bbc11095b7050200fc06982648503025c03896bb0f1e0a3cabd958f24760eec32f869904f61b2c16940f780a23e241d140af815e03dc13ec34f074604240e98ffb0f1e007490681ea81ef02bc073d04d042102beadb834f01ee0994006d1c100821e7c1a78071044256dc0738fb3074e1ebc3e4827d001a07ac190922d23b6094c2c9939307be145a006c097069e01c411082111fea145c2c9800d23b60fec2a980af2ad109f601983252ae2115c8f5859281ef4704110827d0a2a09fc020879f0502299c141821301ee095612a8a7914c6156453640f79a7638b47818deb1d42044c07b927885070d3c1418321245a0d4c17a82530f1e0a4a141c27f1f9600cc19283530f1e43ea140c22d29a509f613e827f84421e448ed854f06420c941168fca84fb11b4020827d0aa610da13ec46d08e2010413e83530f1e587c21b427d86420c9410881ea84cb09243c78353048f0c84a31404180820d4c3c7824684ab0954a798a5a84ab159452b4249a4f648b47e5803100660a4cab380e92499091eadb834f07460bbc93d83a70f621f24005968680831a9404b834f00e208843ac832306420c947e581eb01ca034c0738213045a07bc8e083a3074e1ec43e28293060e00fc3419553055e0104ab48457007202bc22c91e127ea40642c981ad14ce090c6c180ef1a49090e86a90e719f101061d387c90f8a470401083b51ff6010499f84d68083343c157843119fe155c2c98517040e090c02081ab032e33b46868d0b1a32091c6884041808233c46908d291a3a347c123c047048d01066ff80410336357c7008e091bfa091e23382eb106909161228e0503363492122c1ab032e3452121ca671426286c5058a19095e293c7c842218eba1d941a941d3a4f648b40f581e9006207360728292837b1dc43c587c50f3e3eeca168353074a4ce4ab6959283631b6c353861b0e4e4b0c32441ad9a26341a0d0c57723a506761c586e5013617149c4419587ba14543b0888283071bdc33241798f9247220b7c75d237104a62719510824b1ba415592cf228903362ad80cc82331bb4b3782cf0df64b1207cc38317d1033626d83c90b821412064c2330be5030e37682a70da902fe2269146813f09b40af833c80ff5a3c2e185bf191d01f6a5794a3191d01ee3b6953880f31be4aac407599461ee2032c7630eb60d4201fd1b30629001e24280f508c2165c0e8881b102e22643f9843d000e027a009c2ef049649d418a961d0d6601847d9827480230ebc21f400d88be10ca005c71509421b52002c78f06a5000e375917e8003002c6a380051a7e060c6758d43032a000400180ed00f200346a582d905ba35246a68253211e01ec3f090eb1a8100360058d470002001469f800301a2033c0c18ceb00f233742ed80111a9a004c6a4970d05ca35146ae824b0d260d040064013802235340058d47000a34fc0c18ceb1a86065400180ed00f2094c03d8d41214200e401f8d45057a3eaa008c003021a355400580131a8d002e000807905ce0b846a68d490016350410892628017001469f8003030633ac6a1819501da3ad2000c0010192001469f800301da060c675974700ca354406480051a7e000c076818319d600446a2807d1aaa04346a181950016406c03a923f10ae094c2088d5b1f02000c03e8d55021a352c6a180651aa21c7c249892f1ab25d246a6407d80ca35440c18ceb090a121c6ac8d5d0d2a14f2008c00301aa01946a892f51ab6092c002818319d60a4c0088d4b0d2a3574243871f224e355492781bd09a62862032c0051a7e060c2418491091e35546ae80cd1ab1004600180d5002204344108d551aba120c34a8d50801b00540b78d4e8003001469f818319d6066c0028d3f0e0a00040068d4700fa001469f800301da060c6758065101101f60018079011a022c6a48d4104a601ee93180a7246100360028d3f000603b40c18ceb1a86085c84640019a9a00340008d46801705c47f69082800301ec0058001000a34fc111800301da060c6758d43032a49dc83f407b800a34fc111800301da060c675806511ae40bc413901100f6001469f8223000603b40c18ceb00ca01e40088d55021a350c6a5909510f63504b99904080f7001469f8223030633ac009901d1a950056125923c8027060c67580051a7e004c6a1400d800a0a041a74005830633ac6a181ab00f6) (q (ReplayFast.packedGroup 6 0x37ba4b9c9731c1208546fc4973843a085c723496d854e432242fc85f15b616fc636496b80e200dc14984f72471255e25095670fea13dc22049378d6e4d8a497d27b0f1e4c12495c81d125346448b04927812a4e321bac22b06ea5aca491c5d7182124863198635107124567cb91e3237d243671786031c55014603680512cd924061c08a9e80ab01541f5454f89de153a47cd4110b86170456e48f597b62f7c81a8bdc91e70754500813b148123c61c58ba091db13a427b816291d7121c89648e99d96366c1598ee4919f0f34a2348cb8ece0cec090923c9193023416c902e918f17041e48dcd053122f623c933508e922ce4598c730dca2f6a459c6e30dc22ee2454c4ed02c10f8e1f18761239d227e3c2889e914f162c90848a5854a18d412e48a18b16482a44fc6db256d221e11c85671f4917f63b586db217501ee26e81cb00f646dc2fe83ee90df21bc48843b3895e1caa08fc57f030206fc443803109e6047c1cf95808343139c0d08577101a20e41d985109133159498f40f781ee2ae244bd569006e18d496f48938c4e1d9a166c0910599223e201880c9117107cb064169806600840b4487d8f2221f2443c181037e58340288168910b1c4c8bf4881ab1a502a208c4112d5912a60e585b9095121feb2086c32ac921f62a882fb84420bec3e7487981b655a443c487b9cb61c8473b430381fa0c0cb1e824090f31e447f096d881ef03dc52c813b147121ce273851090df22b498f413790de59c409b8135181921be5318a030276290a436d12f289d217e2de85c515f921662dd8aba90af1b6c5ff48518ec60c94a05484f969e1b6c5a948478d2e0d52422ca510db6294a421c8b3066921065f7838107122b3a41fc389070a2f9241dcac915762b241c28be8907305140aa8036847f085411f46898dc21a221cfc78d073d123e24790148e5b03fc39648378f0650ba41ac7752d5d20ce224969086d7121c1b548318dea46d2079c21f01e514562c58514905f1f2cae648218f96184a40fc4d122d52076241912a90370afca4d481985863ed240bc053219d205604890a8902706cc7c3480d8aee5952405c57323b1202637491448fff1b9cb2347fd811235ba114c4e72ca107b611481ec8ff700bc92d47518eda1d423fbc3252af111ae2df846a8fe7161c8ff47eb81fa21ea3f4d4fb14e117de2fb94de8fcf16d47ef47e5864651923f1c05d1f7108fe078823e8fc305840b2805f24111f5e14982d720251f4e0c0834d2001029e1bb80d301aa56449f7811d014d1836115924485d30ba430647cf8eba4dba386c70d0802506a3e6c15b02924d423dfc6f5098a52d23dbc42b084a33fa33ac61b0d52156c33a47a58b7a0f242b296668f4705443acc58b23a91d563028fcd0b311d3e26c876129961412305c5bd0c151d0e18084ab0e55188e2e795da8797186c31183ca8e6f0a4c93a862b0cc11cd63e483130dde1af43aa47338ee64ab2398c38d119d19d633a93148e5f13649db82208e3f1f24add471d89d24aaa28ac15507be1452385d27b06f10b8636e82e08e0b0a3c12e46cd8eda46da363c7cb24464702358c3cf0a211abea80879a8d2316e40e594bc8b3713744b587cd0b351a2ead482d48d131704a1e427d8eda09f2342c4030f1a139c2a5467d87161b7c482467b8ee64b2233ad3e70c9119ce35d94808ce304ecaf741cf8eca0c8419181e5039d19be130921e8c8b1e342a8460d892219d484045fbabfe054c7d945ed8436086492b41d98bd207622edc38b013617147a982ba8ba311349aa84f702c6017c02b92d68b9b1b5436782f90e2906c637e81b08b2f035c06a84410e29160618b8381066915be2df9474882f0d4c1aa82fb082d07fe0ff881f23e1147637e851c8aa707f43034549863253122a3c395064247322a2c56516210fde37483f68a7f06047e782852ad2568229dcb110aca2c7c2ac8b130ace15642c0853a8a7b17ec9e7453b9f5a289229cd59f22a514de371826111b62174a34864a8a6b02fc3b096108a631dbc2dd8567027214c43b785bb0272217a298c74f236d149e032869a8a473c9488b451d8e5223e47a387be89ab069488a44bb8ec60c9419192cf1e6d12e6274844d26aa145a25ad6d725a6061492a44a99f7e24c443988c12a160dc2249c38b070a2eaa245c76d23ed0046246801088e334c42308d2e88db358c70c403b807601140238d2a88c7007c018816288bf05640a39350888727fc2218137027628fa221ca5f026a302221fc6bd26e510f615e805324be477c7b2440f82424fb21f9c319247654520bec3fb0f22139c3ba83df081a55a40be8fc11f8a00da1f7c385237a07fa1e1c11d03cd02de02b80b6873f15fc86643998d461a7c37d839886db1b5416984a11fe90c9e2f081d886131bac68d43058c6a02fa17bc031003a09e2171c6ed054e0b4a170c4af0e4d0b0637891c4856305fc19093cc853b1f2437983110e890a6e385912885330f244e8429787ca145a145d61b22a50a2618c833923b609b40c28036850b017402981c0850700dc0a195dc85030c647e0427d8b8604dc8db4249806600840b041d583aa04dc09c8ac083ab2ba409a8c0a81ef039c57081351805039e09b8139157100fe4eb803f0ad215ac63d40af94ea59ca01fc9d7007e32aa020c4c508f900fe4eb8567190100361a780af007e) (ReplayFast.packedGroup 6 0x7e404e8888869b19741e880870496559c3468109016e103421180050012090402996cf00da214496796f1259e0f44ab3868d0cd20bf4241806b1c4a3854707955d12d6003c047863d02020b646fb9029205e084cb2c84a70be902de00282f5010f00141258053010e49ec05b42f5876a014c036824b2b1e025cb67956912ae0f6452b4109800a49d4043843d2b3a014c12590d72bba0f440848013059210f4177806d274205ec2378f7b2265090620f8f171e3a378c70f83471d223bc407f81a50c06086412088290fde58ac0848013058e0abc8c38d9682eb1244bc64009800a108c206841f00a65b3c125806d001237a47988f1703261484b3e95dd101e19741ec889113aa3c9c04b958f10a224bc4ab8970801300141258053001249ecab380b792e25772004c009084619a405b848302ea203c44882f507e905d600480050846372c7518113032614840ba42f58a423a8a05bc009081a3a42007c3d101264b3c095957a80130014211840d042e0024007927b0cd2021c17a891b101e4044448882b016e3c7426a81ef03f6365c16187d8816f19a436580b685eb37b46f18483050e028e290978c801f108c0b68005001e06fc86b400f800a003c7d9906e801f108c0b6800500a6295c32e80a3001d02de241875e8147040c16840878f1e0014211840d00a64d8c5218699219e1be43b0862f0a260faa007c1bf1ff5002620f840d1e2e108c7988521000a37a47a6880f11222754793816d00a606fc86b8ffb209a03546cd92730fda1e3c98288e8800b108c206841f0496014c53682f502da001408e819700123cc478b8521001e050c0a0827b07b245dc86c400f823a39bc09083250496014c7fd904d01aa366c93981f30c8a48e44fb814704f50026002811d022200cc0158a6d05ea085c211840d0496014c0368171202220ac0048f1d1cd2180c88a823f03de365c3ec8103209a02dc7b183d904f50026088821702e2203c44880ff0242047419280532d9e092c24180090cd20fd41f88521001e15b422088c91e7a435c16f8eea801349ec9c887d6800b01b4125846f05ea29b4211840d083e014cb67834d1ff6062c0028a5f0126036c93986690012021c78b8f270912205a043c4610122021c04980531ff6062c17a8a6d0846103407f87170ada0abc051446181b649cc33480910126014c7fd818b05ea29b4211840d083e030406588171e2e11841578716902f1d7c4468f7f050e3ffc73a475f87ea18f42908f2a88c30304051cd971e1e39a423081f321d2028a38bc0db24e6024c0298ffb03160bd45368423081a205c837831527be053c38b875f268e180c73481172c4d1d7e04880931b3e3cac73a846100ab07cc4b3400980da014c12596cf069a001452f80db24e6021c04a80931ff6062c2378a6d05ea085c0b68423081a107c0048319029e055c8f48353071a015440b93df0ebe21fc07f856d105a0b647758edf1cba148408b88cc905b20b475e487f81224e9c6cb8f0f08c226e2416c0fd1ca63b3408b86032c4d1d7e0488095012623a46cd89631cdd15b610b84830e5a404c08b8e7480ab0244017809504de0b4437c80548013161413a400580a63fec912806d049611bc53682f5042e05b40338423081a107c3af878f0692001493d82932ace036c07282d70e7e4b3c01b90cf04f60eac1e682af147e053c8bb816b21b21ff42b6800914e2120c396887f0fd500266738f231d8a3c3c0048e688adb2ae476c434d80a65b3c125806d019e035456a8a5e85eb29b4211840d00a65b3c125806d05ea15b4042811b069a033c52f456d905a08641c6841f00a65b3c125806d1c56387c4868e15090603fc86b9275031619a43c795b72aa211bc1208e250ada20aa416c41f00a65b3c125806d159238ac70f8e17121a385424194a706920d0486b91370cd2062c6b488c908de48f471280930c7a37dc446882d047d23260908143247209ea17aca6d081a107c02996cf049601b407e82f5159238ac70f8e17090601aca538349068219a4464811d024237dc91c8441011608548678e33055e0b7c80448c980d603f4237923d1c4a024c04a863d1bee383c814821511912b2602996cf00da2b2217ac0532d9e01b417a8ac9810a046c1a2834d019e005217ac40d1c3e107c7158a6d05ba086407e842300a65b3c125806d00d6120c17a8ac915ab1e3c9394acf8366046c80c8188959308641c680fd1c5e2434adb9551035e297c12080872e62209a17ac05301aa0bd47fd80851c1e062c486808d1fe12ae6772872d1dd529c6779872d1de929b62118ea3081a3a4453681b31c0e14840c5841f1d3a120c02996cf049601b45388a79a66e29d6a5383a294e319a43c783f5111a3dfc97781751c8a04440498a5e94db1034748841f1d3a120c2118ea300a65b3c125806d21ae3fec8268e87019e03540768d8524e602243c78a5f02220c9408d811d0242381c72284410a42087475582df207d297e91e92cf066e09ea521ca4314af092c02995dc94a714844664a43a6c61894206865e800b042493a8085000928fe125805300da52548d094a504f600cc31486f71101280606184a1234927fe49893ce93bb0e141c08ac293b316f42e28a9293af331c2e78cae93931bb431a82a50da126fe3968e5a933b267410e8217044638ea4cec99d042a087c6fe499d9be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156125805514f104267d9962080d701ac248902a80ab0864125800503f2029c004805300da3ef4084841307fa57fc0498091012e36e423b800f1ad2381c02a8df682135a7c08442198436092c00281f9014e0864004808300a601b44048695085e126c17e824b219e08fc0db82c903a244ca11fc42f09365a8488c421b849600140fc80a7001206e47d9421983f20024002824b00a6086421481b904361accaee421b84964cdcab3873e8433001400481f90432104c125805300da086c05386b3219e1bcc11f8739239108feb4d8707021108f63c782148437001400481f90432131c1258053266e49eca53821b1f7a56dc8bb8f372526433a10dd5b72c4108660fc80050496014c21795df0e7e49d4359934d219d085618c835283f3092c0fc8a7880f70e1403d41f980a61adc86781f90f62082616483a883f3092c02980090d6e09ec036819303a3025c04385fa83271a0c8bf418d8ece045627b811482e30e7c27893e2822b13d401b41038aca2d82004c0532d9e092c7fd80cf01aa49cc3c78009068a040c35b867f00862b3ca7a805082070d140298ffb01aa49cc06780052d9e092c03680a70676046c56794f5006d00260298ffb01aa49cc9608008814f014c13d86252c41021e1e0923a80270ff442a8036801f358c23680131ac900260298ffb01aa49cc3c780d3019e5b3c125806d0012003c20c86b70cfe1a0c13d831906760d4c08e9665006e1fec27a80a7002b48b47e5400f800a092c007876306325882007c0531ff60354939878f019e01b41a9800f0c4a4d4408e8042801f014c7fd80d524e61e3c08580d7019e0014b67824b00da58843b3833b02563d04028840f02c60ff427a83c1085e1a640538fa90b2618549de8dd28013014c7fd80d524e61e3c067904d000a5b3c125806d00121a0c3469621063211047a0833b2aa208340b14009801e1064004400f80a63fec06a9273209a5b3c125806d126e09ec18c8fb3001e08343fd401388ce3882007c0531ff60354939878f019e5b3c125862d00a100260298ffb01aa49cc3c780cf000a5b3c125806d0d1e0ff4b10956900a20cea003c6f90081001602996cf049601b421280051b72004c7fd80d524e61e3c0b88015034a063400980531ff60354939878f084a00146dc96cf00da092c0b8840d21ae005408883b90cd24134211841f0012021c7b5804306a618dc32b83dd26c6003c4b5955d05ea08247d4911b1f563ecc14e80071c5a36b43cc8136800f184408a821b1e1a328c0038f43020504566fd81151c05063600980531ff603549398425000a36e4036824b02e207440c6862500850636212805300263fec06a9273081a108c002806d049636e40b8878f03a20024b6780150222413434c87672aba0bd4276812b09ee295c7d48199031a064a0ccc16d042e595c1128e428327107c21180531ff63ea430884251ed64134104866921ae10340c9819903f23b5476e91891dd107e601f96e0832734140c98d7083331c94826820900a63fec39a8a988327064c0cc41d180a63fec06a92730f1e36e4b67806d002a069631695508333028c2908199119a37120c9c1930145063624084831bba364c7858e8d03f61354832891a82e30c9418c92cf04f5004e125801314f1045639296fc802701b4029824b084a00146dc811507a255a49678013084623240df40a3814605c2096ced51d06395c6c78603047d048e2ad856516cd001e3928df10e4a384c6d48dfb1ac238440f88006822b01b40298425081a00146dc81090d1a1e3cb67824b04f6577419b88ca82131e3c12593630d3209ec31785fa8207388c70e83b1286103ce241848709023c4205bc72d1db5004e21280051b72092c029806d0366004a04ed74b22d5010e125913a802757740bd92ce801300240028db90846103420f805321ae3fec826878f01da004c0438043016e267404e899d022638fc74c8e8f1d0a35fc74581f90a4203cc4668e81260a3a5205bc40d08460014004801300a6107c8268db9010e010c0898ffb01da1e3cb67806d0682005409687610d320bd405b8e3f1d323a3c74a821d14a502de10b809d92360634808882b250608f2021c24b1bea389c6b38e01042a0694021408780a61e3cb67824b00da0d1400a812724725772009d04d0412435c20f824b00a601b46db8dc7000207cc009962b1b55004e10a8ddf1bce05b408b8521033223344fb8de50c8a13ccac74009801200146dc8423081a014cb67824b00da06fc7fd80d524e61e3c043868d001e09ec18c8012810f4d8c52b40138ece04ac00a4009800a36e4125805300da0272002c423083e092c029806d000a00240438de91e6238ac74e81a5002639bc049809d82464b3caee4013883e014c74e83471de608646f496cf049607c40218d9b0122040c826809d1022209c11e80fd1dca0b1c009409d83e2045410c913d03a23b2c2ca927b0c5a1f4a021c1f1022a03c40218fe921c64352043c00514ae021c17e824b2ace1a343348693021202dc2068423000a0024120848300a65b3c03683d10cba0f6404e809510a24b3caae896b001e40046d78e251c2a37dc31e810111121fbc1598d690586013a159c04303f2492204ec24b010e559c3348109016e1034211800500120904241834d01260244b158daf1c4a38547078df71ad218f408080430566) (ReplayFast.packedGroup 6 0x4c520cac06d00e6133c21981950052006487991fd2cb50656039806d2a6105d6b5387c72a3e05d20c9c0b30df20b520c7c18f00e601bc03b857f1a6a4e020bac58f099e05d20bbc6e10f4905d6039806d086e1af4a9d40c58b8603120b9c63b24fd053e2c58157294104b6370861b2be5045e037806d0afe070a084c14f037504062b9858300ed03f60ae95870a2d03d64c4895d130a170c94640f38de64722065c3090ec246fa063c621079503162ad93148183186c3538648816f13a48f540a38ed64a4204ed45d17320e2c55e408f89d23d12046c383070a2aba044c6bf07ba1624907879c80d71d742c491b880cf162c0ca40558c56092c330405197762f142ad8bbe805f51bc59540119b6238d40fd81f11ad5002660789231835001602996cf049601b4002805502da04240dc80090316020c053842b0832004416b80c7019649cc33486870d6e1ae433f8683219e09ec0a78337047a0144046802f01220b1c16191771ec611641d5808700ce01ac290978f07e101ae0358edb05ca3aea035c2d905be3b1a033c0cb0182019c0358ed505b23b0a033c88d20523dfc4518fff10f612da017c06d00a6092cb6781090012029c20c801105ae49cc343867f0d061adc13d814f066e01540b6823d011a06e40c5808308561ae402890cf055e19a406580c7000a00bc03380891e3e3c146d0892900d5022604481171ffe028c4038efd1b321fbc8b040899cd6398c0fc8d7680cf032c06382e505be0224047809d0a42019a04ece57036e392a047c1171ffe028c40390110fde20ac09681b71b16458475f408981123ffc4079011112220ac035812d036e3b0a046c3c32cc9022672d81b71c9d01ae30096311dfd019e0ba817680a319a406580c72d9e092cb3283c300d60b9416f8067036e3b4c77080511cb101ae7388f3300a23c62033cec91c9a3b04028c117014500be004801105ae49cc1258053014e1adc13d806d03a1004605380090496014c03680c5294e1adc13d81d1018a092ca538053014e1adc00890cf0592064a008c0f3001204241258053014e0314a5386b704f6053c0a18157219e1a0c33f86b90ce619a41a08349085602742e3916b083201540b69381044a062c0dc80052d9e01b4b328051078600bc7b183ab00ce45dc22c821902ee201c40788951122123c0468f09016e004477c406784961adc13d81570d0619fc35c86730cd2171c8b5816d270208940c596cf0112019c047808d06d601ac25896fd01e9019e78686b7219e0abc33482250316019c05b842305fa045c2928172805f00bc2d684f881e704241258053014e0314a5386b7219e1a0c33f834106925b3c16280510d9d0316053805502da014c12597750d6e08f413d408d811a0404214408d890a0894033808b1cd60d1471e8e4b0e420234401408b8116407a028c0970ece0f04028409d814e1064215800903720154002824b00a601b420983af013a29d405bc18b04961adc341827b1e663c6474f8ee71e020744290821701fa0eb4794848903ed027620983af014e106421581090012062c0dc805502da019c0028053049601b4047927b0526529cab380db01ca03a417d887d016e040404e8ef71d4a3c7c76782230906023480987eb0b46044408b836303de079473b409d8202062c04e80c5023a03cc2d28ea90e5a3c82079c24706f23f2a062c10102da26740798287090639ac749811701890a1e0339013205e045c8088e6b050e391a079c08d0116395204ec16d2b6e062c03683c501e600dc088811d133a027480985f30761023e0c5816d2d9e092c33486870d6e19fc341827b029e0cdc3b381d1078603cc4b980b70202023c7968f110e5a3a5a05bc0b71dd9023e04780671002404c44881172c6239aa1d7c0a70012020c02a816d00a65b3c125927505de1adc35c831504f60b2489a823c86d7121c0a7866903161d9c0e883c306d60ebc1fa96310c02148477f43af887a399472f83af08810f0e04985d9031a0f0a220c487068a399472f872102025b1a21ec48700ce022c10e811711d6404c214c0ff1d050dae44690291efe228c7ff836b0689104e1258053014e0d3435b827b0012433c33f86fb00da104c16281d10d9d0bf617e8ef88847398472c8d7322fa39b2209c6fb2cdd05cebc68172876302340458e50869b092c53c43459cae26fc71c40a7849629e40298345219e0024084824b000a029c0a1808300aa05b4036878f052208f41ce96a10699011e02390d4869b00dc07583fd25e50d1e6648cb1242a32521a2c24b000a029c95c86b304de1ec491783a88373014c12596cf000a04240dc8ffb01aa49cc21680a7066e435c17a90cf01ae033c80c904d0f1e01b4316896d031a0144aa387fa85fb019c7698d951e123a3c16f848d042e45f217ac6e925710ace3c8855126321d9410d41098496042453c429d8ed61db464a4089811a02240478d8c81eb03d407f8d8084ab160c28c42419e82145a11fc3ad00d5086ea5f95c0807f00fc12a40b7816e3a22084c24b00a6042435b827b0632010a10cc2190a425bf428f8ed71e2a1c84790421980ce086c2928f2f1ce63cec10c8ee884373c4c7338f1f1daa086604588ea83f314844954109800a092c10c4055800a092c00481f900aa06cc08482199f66029a084c1b30496014c036829302f6577406d91af0211)) (q (ReplayFast.packedGroup 6 0x1c8c38c93f88c7b0e3490c463b89b604ec42185068c735a342e18af88c430c647d983110671184620794528c1b13c42444603823a058a300c57110e517f62b886128bf71f9c8f981f1263d176e1c192ae8b37115436745958aae56c2248d289092220822b6c7110e2603aa2a4c71125e612748bf453f86263e9a22dc4e70911066e271823c80db075c21e400f801e066c0368cf708b6119c67a45258e8633fa120c06122c502ee08280ba8033006412045238032249a159c0190565063600c818c8027006400941158032045210dc0190435074600c81d082e300640b84521803224820d0c0190341147e00c88968a1f00643f144f7803220e227ac01910f1135600c8880899b006442844bb803214fa25bc0190f99073e00c81ce896b006430644b1803217ea248c0190d8d05f600c817c824b0064092448f803212ea141c01905050a2600c8288881f0064207448d80324d42244c0192a2d117e00c845e890b006425a43f380320fca14dc0190535120e00c923c89030064b6c447380325a2a238c0192af511be00c949888db00648d7446180325ad2220c019268510f600c95d488570064ad244298032563a211c0192b35104e00c957287eb00642a4439780320e5a1f8c0192ab50c7600c831c87970064ab443c38032428a1dbc01928410ec600c9352875f006496743ab8032403a1bbc0190ff50dae00c924486c700643f94349803246521a2c0191edd0d0600c9138866f00647ce431b80323dc2188c0191ec50bf600c8f5e81d7006407542fb80323d2a01bc019006d0b9600c8f4085bf564c1a942d98df2472216bc3c90ce905ce0b986390c821d42162c6ad0f560f2410c87470e9223849bd427f8df248120bbc5c1079205dc3a3874911c2274210cc6892745083e37c80b305a507ee2e3869083ef00c4a6841b78b8e512a052c0192c22078c8df844d0dce0ddc29186d31ede13340528478832b0a9ca2a80c2817b02f4965805907ed063e0c783772c21063e375844d017e1b4c316912082eb46fc9c78761029f113405f915d0b59045e00c8115218600da084c7670203006479240f58dda1ed2079c2a3016603cc1db83c122e103ce00c95a5006e0ddc10740e387a61442070c01902b255ba06fc7c728290346147952a80ef2e141ad8b2c80e7046c0c44071aaee0622036c47119e5006603680190f8a47d44c4406f8d4e4b1a036c0190f0e00642c68fbb0031009668b81ab1c0d008e0cd81971a4d0066039898f00e2008c49e80e301be01bc036821900324c242f989890b9e091200cc025003204040b3407380e626142c18023043224f2039c023004a01c400c84fb02ce1f2c0fd915280e3008c16289aa804701bc03680230d4a26ac08b81f7131e26243bf855f0f3624444568071037604bc0a8921d130901c64d580230d4a07dc4c781171312157c3bf879b122222b4038812f01ea055c03b40719356008c0fb898f022e26242af82fb00de01b4b03402789b61b32011c9ab2be2008c07080d10aae063c08481f7029e15fc4c78969130a26244ae84db0efe009c038831504de1bdc95240718ed2008c180807300da0c449d786ef12ea260495286e504be176a013c10912ba1da40118019004e265403889a3062225d413c838b0dc60cfc09791b680e31ab43cd95eb122204bc2fe91df12f9008e16b802313560a1c079898f00de01b4038893d035a0a1c4c789ab004603cc038893d0ad6106c0ba857313120b9439883a282eb008c143898f135603cc16c8071895604240a7895d2d6e26142b295f1083615fc4c4877f09b651fc3b4807300e22344469891329761e6c3b1831b26ea25f44cd90bb0d521b6432f899481e701bc03684270432070c49e402380e601b44d582d700461f2c0798437086606542ab85830af20f1c4d189851312136c0ba8911115a141406285090b82257409791c9130211cc1084175a7c2579c4cd40f380460b5c07989950f96472432c915281e726ac16b80232bce18dc352877713361b0c30d82c102ea260449e86e101e6192446f89172ba24c244c440f380e601b41e383c90862160c4c240298dd6472a011c06d005201bc0e1898f13560b5c014807300da10c421b86a501e626142dd83c7127a008c4c481b70fba5742079c3c7131e0f741eb9213132a260449e86e10ad603cc350899b0c36503a079c9892ba2244446d865104be454a014c2d726120b5c16f898f00de01b44c48029127a164c1ee83d70a1e260419f827f01e612bc4d1402993561dfc16b82df08420f1c2ab898f0212162cb5b8985036e22c4456891911a21e6c01483d9130236d44d182cb8b9e4e2a014c0290032265416583ea85bf155c4d5807300da10cc16f858b0afe0bee352898f00de01b44c289890efe1e6c48888ad2c050b7e036807308661a942ab82d713560b7c2b9893d1312574448c88d505cb24f44c780fd28f2257216fc2d705b34c242c942d792f226ac1ad893d031f07dc0c742cb8d5a268c3e490f2858b3ecc4e78978850f1f2c1d4421980de01b40d640f38f920064013821901e609e20fdc0e101a2006401391c907520b240fd8314847b0e1434842198032009c10c8274844b16ec2e5859a82f31bc40bc42198032009c8c2924a842f136c29541fb8e6609e20fcc58d1f7507de2c795f0821301bc036810883730b2c10641b793a6) (q (ReplayFast.packedGroup 6 0xf94289851107a613da1f2c4eb05ca13dc1f285188a9718c42a546118ec212dc289454b8ec218bc27b85128a53593c28944fb89f628d42b18c0089f7156c2b48a3685e713a436542df8b8621620a2c7932c8205143c882f30d5a36e416f8579080613ec5b0875309ce08a44399695079e06141e5848889f70bcc356852905be05143c9857908061d2450c8db909f61f1a294c2df0f3a051216fc1450f220bcc35687930ed236e43528b7d080607ec50c856b05be2d843ba84e7225e15cc322885f16a6152c54c86e10b8e0d6c7e1922b11a2454c7d990bb0d2a2d0a16fc2f30d5a2df435281450f2607ec50c856b080636e427d85bb05be2a6411c835b24560c648a98fb32dbe118c3bd803305ee4f0414485c70c790b7e17986ad0d4a05143c981fb1432100c1ad922b0c223eca0fdc4030f2206042bf839f27d64c64277822126ca1a620a2c7932c820bcc35681450f1e2db40fd82df05e61ab46dc81450f262db40fd8a190ac61f2c3c7876906b648ac18c872322a62a643af838516ea138c2eb87390d22587437082d9109d0e6617d861685bf2d0c0ffc321072a0b7c9d941fb8f961ab46dc86a50b1e1c84a3b82f12a3e1cfc54c8b4316a62dd41c286e10b8a138c0fd8b610ab651020fdc7cb28ee2d0c3908a99070a1da40fd882e833708bc0384173823a07aa0a2c7932c821e3c17986ad0f2636e43e681ef028a19a45be8b6d143216fc3bf823906b648ac3bb831922a60a2c7d9812f0d2a173c5a1921903fe0e345ba835311da046c1bb850e828b1f3417986ad16da0bcc3568b7d02e62d842c5855f03de1e3c3b485cf028a47bc0cd8b4307230c841ca93db276505163ba878f1b721a940aa8145091a0e44191828f01a214a41cc84d9077d0e466dc8155028a162c17286b1006d08ee93783a88337162c45391ef16a62dd4370819a82e7157c3bf85bf05e61ab44d289a1031607bc3c787930ed236e426d817324561ddc18c91531f6652ec097869506ba234c49985cf242a20dc5a188670c0e0bac1c896130476235a0b9c4db0b7e04ec28388ab116a05cc5a18321072a0d4c0b693ca8f9b1e3c17986ad0f262df454c8b6d0f9a28643eb8b6106b657dc91547d78abe1dfc3c985bb09b60d6c91583191f6652ec09788d30b9e141c30388ab032e4aea3e9cb430bb62c723e6c55f0efe0bcc35687930ed23ef491585cf0f9a2d840a8871d29aa162c10581bf16ea2d4c0e3816d11851f362dd84db02e62d0c190839527664bfc1a981c72a0a2dd20b9c381062e05ca38cc76507960f7c8d845298ef61e3cad7869b07da1bec294905b24d119a63348ca90ac629da334c56b0abe29aa179cb830f26590433487190e921e446dc86a50af2100c179938304525a541e78185006e123435042f38e32285417981ef0f2636e43e3c35b24561ddc18c828b1f665b7c23187a5830a0aca179c6ab0e3219a41798b010f3b15e424842f38e3219a46dc86a50af2100c3e588210c2e179417d839b0522436c179869c8f0f1774a124749830236e4352839f08061d849f595af0bca178c14880eb05f6020caec47198e322e0a392c14b006d1c6638c963e84fb136c13e471996d21c9433487930ed236e454a8749142a1e1c5b985b909c6175c1ad922b0eee454c7d986950e322cfa3c3ca150f2601dc3afc78f0eee0c641458fb311da40b23a4c7cb1b721a942c7951f169e1b74178873f16e6138c2eb823d28ee2cfa39fc6170c26178417d42f187360a4417883a28e33072c1c286910e32418239cc5d709c60d441aa838d02da1ef2398c3cf09ed149e7d4881e85e31e3c17841a58eea160c8f781a50fc10bc617882f30a4d1cb619295be8e4b58fc3c986691b721c8450a80770e471f2c3c787770632454c1458fb3074e0ea40a3845f072a0e740c48355051e58740c682c725cd1c862c784908e2f177c389c4530b5119a63348b788c230c643bb8db90d4a056422f86110d430a3cad746698cd22e0a322c4030f1e36e4352877509ce15cc9c194f90c8a507c1ef83cf096e061c21195128d271dd4274851707be0f3c335c62d08e114ae18b877d0ed2136c295816d037604bc90e88ab1e8e1f4433592688a57548c295866b21d919a63348db90d261ddc18c8fbd2c7e28542b58fb32bee04bc22f877b16ba16ec3798b6925ba2dcc2e586a111311bce2dd85cf25321a86456845c8d271e4c349922b06b62852349c6690d421e4c6dc86a52c7e2cfc91586930f1e0e04379877b0cb22da40c084030afe58341cf93190a9a020c11083450d311bce2de85bb169e53545ae46cb8eea513488046598b9e1da432c46c78b7a16ec62846a18cd20c841ca93b325fe071cb1f8b730f1e16cc3c987990f2a01dc1a98a1502da06042e594ef16d11a4e2b2855f16ba223c5b4466996f22e0c54a86930cd11a5602e878f06420e549d9922d06a6047412693d9091a0632349c3211b7258fc3c786930eee3df48ef805d072a4ecc9168353023a09349ec811507e51a4e3ca87990b7e0c843c9876900ee48ac50a8389072a47345b485cf0cb3117432c88ee8d1b05ec01b468784be04bc2c046698f2636e43528b79170658fc54a8b3f0c5a19a45b484032b5e0a3c343877706320a2c10d468780ee2854447811e8cd316fc3ca87990ed219a233ac7f72af919ce477845c8cd3173c22e90bb0cb3) (ReplayFast.packedGroup 6 0x66a095c8cb0026163c6dc814525720f4403083cb0c4a1e3c3b986a50256070426a412b9b724ae41e8806107964f7c312878f0ee61a9413a805501a204ac983831f080e0efc22b85a122d50496312878f0ee636e4352840304360a3c9834103968e171454640fb8b822a2a009c6590025014e0d987ce8027051446580fb04d609bc18c819f000a014c44a801302061e4c6dc8509024a3fec86b859301aa035c085871506520f441ec86570cba0ebc2e6897108ae0ab40f191df06f604bc1c685968653035c352842f080a00cc88488ec824b03ec7d98145112a004c07d88cb033e0014284812f03660d3c1c6841b0d562dec5af921516d503ee44a801305fa03ec083c35b07d903ee0cf88cb00a6225400981451b721a9407d83c707a20f6432e83cb10a204943bd82fd0206041c2528b4316fa2d845c38b6d062e136c2e787510cda3e8217ecb2f0d562cc20cfc895002605143b98db90d4a0ca42ab810307ba05bc21c8435092e198c0cf831905fa533a0cfc6a507ba198cb5290fb006a067a331c6630ec21442081c1030d5620a45bd410382062df217ec80b02960bf234dc6f709a90ca61948659828a0f7407d452b81ca034c18a44b18eb61d8c3b08773082e046c0c480e5045e23221f6ca170d562862194c14511960ca444a80131b72189c1fa86a510120fb4258865904e609ac37488ed0a560d3a32cc38d0b2e04bc7d945978ef6106c3558a1716f62d7c3798b6a8837106c5b0452b82363eca284c3191b721e441aa818505f912c61e884b088372df490a8b6c865322540098329083e1aac3a94329828a225400986a510120f6446586e91b720f441f083cb11d2106c092c1250652465a092cdb9028a1a94092922c8837041c2528b7d16622d8420d8b86894b1dec3558b7b16d6104432c441f96620d6c50c441b968614ac5b64411965e0e045a04409878621ec21943ed80260d34465419f806600847e786f711d905b614982ef059d041e05386ab16f616ec5af40a796fa16ec5b04013828a1a9400983dd101100f61ad8b2280271e3c0a286a501f6067c0a28107014e05b46dc80fb07c20f441e586250f1e1dcc33a878f028a18943b980fb07c236e41e8828f006e55447d98145020e029c3c9816d0b261a9421b878f0c4a1dcc07d83e11b720f441e5828f031a048c2388037024e5544009803c82db051408380a7024603ec3c786a502da067e206937282db051431286a50f1e067c34d80fb020e0f846dc83d107961dcc98383bf09b21bec20483ed078e029c1aa94db02da1e541c681c5025e14243dd419f851e1e3c0a286250ee603ec1f083d11b7200dcaa8813f82f64e8207dc1450d4a2022053c6250f1e36e43528403260e0a3c0538921075d029e0538662807b17ac0cf879d14ce39cc7168d3b1e5e00f407d90a0825718943c7805501a212949834107828a18943c788950ee61e4c6dc86a5125204fc37b958d2cc2197c138841f27be13544f08411099a0f4420d84d726c64c1c0c6810701a6165c82789210242049c095956b007e1b2c67d891a827f1a940a28929112a1e4c9ef813f0f6208ea494c49709364d8a09fd3df0c4a1e3c3b98db90d4a4c6c32f89e1082210341f083d108364d8c98383cb09360a3c26b88ed031a09d449087d70b2e400419584b12aa200fc365812b1ce63a846f5813f1a75249e27b95ce9247178430a49218ee6189caae491b9b3a34ec4e58e2c83e7367473981f31d41243693d95670da123b66dc86a5075e11b432f48eb8f92480a3f6c7ed0b7616f45a348e98f221dcc6dc86a50c4e2024aae84d50ece0f8418f8f652cba128436847ed8fda2d6a470c185082d232e4658144919b1594a6148cb8d4a4dca464c62b11870a4c03248a38afe59fa44bc2932ace4b5244ac14511231bbc9f44723873a1c8a446cc350abe30da444c1412ad51c3e3c7870f05221a6a206c40d000a4c1a0e0c17b06aa0014aa881c09103500c571487f87b2202243dd61f08ed21e6a0982d090e71d8c3ad887285fb0bf431483f4896309ac258487386aa0d4c02a94a690b352ac2f948558c5613da428d58100aa3f02027d2cb009e10e2421c5c115b120e61e4848a905b001421a482b8b7616f462947bd871204ec36647318b1647bc39892088e17136c2e787bd242a04bc0b681ba8a57173c29543f1879e0fc21acc3210e160d62414c56516bd1b1e3638b78904f00d40108278903f564c1a748178b8a314205cc01d01711f1e6568cc5243a32423cec7f31bd51d4e597835b142d05163e381450f3a0e7438487529023515c65c47c78f3a051435287c91b721f1c373873a83b313bc0ec425b84b61b4a3f5c7eb070e0e04586480f8b0e185a3a9c7c91b721d4a403c31922a658741a8480389d24d52400c0d71ff51fee82f90388fe7299c1ad80088fdb16ec2e08b4c8fd72c841c18b0a8fc7034c06b85f08fbb0e741d347d781a6531a3e6c56b0abe283a3e3c39d07361c923ced15102891d7e3c980768ea70cdc1d4407780ee28523a4c77509d21d9a296c77505ca11c2284c931126622b445c85090a5a2d5a053c0a708651c9626084d301d51a5e1fe84f90d2d048e09187248e735474644472596ae157c5ad472382fe0d3a365cf6d19f6299a1bbc02106ed1a6621b94051ff51a5603883528cd30c640c4811b067519160af87248c7b)))) (q (q (ReplayFast.packedGroup 6 0x324c98f8cc094d329a436f86dd0db62ed2534ca6917b21b946384a698dc21b8c5db4a2d94a628b2530c6d90015297e36f86e319a9295e1c5838313e1294e36f86e314f9290e375800a867f0cfc133826d0f39124e898860c811b02342498ad08d1f0c643bb82fd06761a3a3c6c78d091a1a8a51fc0e901ae0c52306c62d0c191d1637387448c1b4f143068036943f1fd42e648358c5a20d2258c6250961003e5aa800f143527de7eb9275074918ee81983a8863b0c7431d400b80161b4217cc2f9055927ce36985ef001618cc7bd46d38da21b4c04b810093b31f141d449d596264ee4588402581e23fc2011c0230049138e1c284e293a700cc010816286830d0430949d1870a287a03dc76d00f5090ea708242939f1d8c1e2462f8ec618bc318863a848732a42eb82429207240c395433b86720cec02e8f688d1f1a3c1aa49cb89b6488436648c78d4e186c46346598cb2318c2d98c6a937f2a4c2dc8b7093731844a2c49b78efe157c83149ab8ab6418a4d2c64913471d2c28542d3812a0244169416ba2d205aa4d0c09501225b023dfccb90b722be2262c6f50b1e4f7c1ec87bf098a0104b0f87d9086126762e08bb291d323a4600855f180909be13792bf23f20ce41e883e10639266eb0f8430932b16fc2e18a5a931f16e453743d593f6157c4fb42418956260207ec24101fa26dc1ea8412931331442578c88930b056c0a4846c930333fc2148078848346740ae824101f91496292819291e71df49a741d591e60754530492b8b8624aa29fc6f10a7d1f463b787d082ef15940bb4537870e14da44ac6bd1129125e1c184968e632524398480f8f96203a068c63101a1030636d80c0853b1da414e497d89d6543a3aac5b30ea91f563b7943486db0db43684283850609ea034c0690fa9073e19281ce87e71ddc1f9497986325b7a39bc2ef0e6d25d6ad691a888df525423749738dda4cea4b6c6db27a50c7e374831e88d71b94235448f8d7a123a209c413067d220644085650abe2b7a478c96d070a23c24b6cac707062a8a4b5c3b900bf017c1f5496392c647424b4c77709ce4a84114814b091123de47b84ef0911259e2d985bf15e5258e1ef83cf0c8a0b94b17495d96620e045a147bd886a10bc0858ffa8837106c3de495784220474106493d87020d6c50f49378f56560a499c2e5255524be5348a728d23171c34244e389c6175c34846858ae61a12496c5c722d517de2c791ec8b4317dc2e285a0925717044f949298f96547a355c6ab153a0e0c55843978df211f423a80b1015611141cb4473aa362caa1cbc39708e5248698a8a8e9087210c2dd85c315f5210e64585bf15cd20f641e96b1108523264648ab50b822aca464c5c30b8a2fca282c5051191246e09d928c91d315942ad8c10838332840e048cb838a046c0e148c998aa1714574489587ba317a441c3d708f921ee1ef805d0a311ac62c585130b161ac427b4811a7ee2042269c4d3062621e6041810e902f36cc6b68d7b1c6d16dea228c510b6e32123cac795102d1ce6a0b873884cb09942e58ca690a30ebc4414817902e2b9241ed6b115cd20ae37884c7225e0f5c41e847d2c3e51f2414c829155a0e145d3482987160e0c566466387120e1c542465da85630221bac65d0cc508ae1ba822b02d705ac19d480b88362cfa3deca8907162c323d9d4b3180a17045fc433f86720cfc0ac831c8a9b39ec69596371c1508ce119822f0a99101e2038beb07062e623cec31d01c20cea3ccc9d9169a16fc54547958b86170456b475186720cec17b96dc8de715a457146cb987a158c52546ab87160e145c6466d8b164822081c38d255103ee08185c301f518e6b4686391911135626a96b716b5198e54283891615013e9b5804e8cbb0e1c1c58a868cb316dc2de8cba8bfb21e416745e58bca17f222dc77508b518ee322833a8bef2bcc2db8ad68b4316e46304597838e5372284c5c30f7914162e185c115b513562e185bb152512961c4863a83c304540f085ae892f0e2c1c38ab088370e141c18a84880f0e041c38ba487db17dc5de85b5179905b693d816c865320b498342fdaaa2058a16fc0ab08f109d6093835280b3016402e821083370b7c55a85bf180905be3b18416828b16f481b8836824b20ac63585c11915041e0838c8d0b7a3152083c5bb296d01563d98c8d0ad62982009c1450d4a004c02a8107024a5a8c1ee858323a2198c0b7876509d643ec0028acf06a9049602a81450dd22782083d6a5028901560a286e9020e225402a814522a609bc135827311da189c4868fb3023604741a793b307363e640058970820f0514374814500aa1a9498d827304d623b449081070336189432f878f081a1dcc18c8db9031a04920e0d3330a0a17046324107828a1ba402a81450d4a18948a9827304d61e3c009865f0b1e23b420681432ad5015644a805505fa041c009858f1b7207040a2801303c71dcc86f41c18f620a1c1d386130682185a02ac1450dd201520cfc39b069d066e0958b570ac62832095c55b0ad2283a02ac7990f1e232c0a292b900c21dcc6dc83d1079618940958055031a0ebc352840d028a4ae4092c14507a20f1c6dc83cb028a18943c7877308e20494aa8812706a636941c68a0d1422283c99985d7125a22aa02acdb925720f4403083cb27be18943c787730d4a01541a8835511d2) (ReplayFast.packedGroup 6 0x189c9d8877307c20f442118122838311a421586e907ee189c9b986bd275224844ae83e127620f441e5877306da086caa08b35078e454c009877b0381257637486272b2e4ec400582a5057e0ebc0ee820c88d310ac490954107ee0f849d883d107964dcc37493a90d7a2cd41e3862722a6004c3b982cf054a0ebc10d8ae1187a07063f6879b1222257423488ad03822ee2570c7ed2a82189c9d88773022a06340ee877914e21e6cabf891112ba04bc456850d1771248621583f707c24ec41e883cb26e61ba435e8b35078e189c8a980130ee6016c57082a504361dec3cd8911115a2b4c4ae8c6d177219c4490446f98163004a5c8c0488570fdc5e2842b26e61af459a846f189a454c0098c7a977710ac31386e9177510ae9d88395245a0aac215446f87ee0f441f093730d7a2cd48a9801308de1dec3f685af0fd6418a5e2c3f726e61af459a83c722a6004c3b48bc50b5e1dec3cd846918da244c6354bc587ee0f841e8846f26e61af459a8ad300261dec2d78bc488df0e5491682ab08dd039e146800a818b572c9538911115a4ccc28680e7018931ee2d78c758fd6562a638c7eb20ba2c8a5a5cb2b164a1fac9a74b358ee61ba486f442b87c20f44215495d98da25741c08b3488d324444568b4b08d22d6c9998b7098db2cc4591846916552cd659e8469166931ae58e8b7516a60e1cae94c6183062614992489b87ba318207cc0f9172d11a648b87db1222226c2344c658026562a55bc4250842071446596c4907f20fc55b4abb956a42ec5f1430386062aea551cc630ad231941c48387154531965c8838b1569318e6318389070e27b2631ca1d071627ba181c38b07122e5a171d6b314e10b7616e830280b725cc02d82e296972d1c9998b4a88d311a4170843b0df6470a410c821084e512a630c6b72819317e93d800a98b7099437e8242825b282c0968a1698ab1b843718b0e8ac31584a3c45f795a60d062fb87cb050e47042c78340969f2c643728b4e8907051c18c877704ce038424180872b55314e567843486db0a941b64c51962e16ec58846af8efe1aba624c11507e531161e1847c84af095c23680db052530f63bf877d16d5124e37684928c6b0c6496f86350c8910de1e184368bff17fc8fd4c3981ca01ca61ac77722212896512949698631bbc35e90f8985f131c2184617a6d6185a607c57723ad2f563e68a1b16de15845bf41538286054c01b4b43810603aa59fcb13251a2c421dacc471876156461f405fac3e042c1da805e8d5b2d0c59b8b3f167a1ab459a4bad8b7a16ec5d64a478ad6291a5decbbd29d10b5e5c182d716a5213e5ea884f17052fbe2b48a4a80bf017c3f8833c8de75b842b586f297cb31d43708cd097b731146188c4902ee30e2546ca9515262a340bb8a8a91e72e1c5be88f316c12d665ac934f16e1213e36e884e97b330d41628c2e949325249048af523dd1b2e52486ca91ff1da447f4aed8dbe1b6c58c45a996f22a542d48b6887ab0f542b58aec94cb29946374477878611da096c3c902590b5e5b08b6d05ae2e1a04fc09f0672099c18e4a498ad6157c5244bd58dc2213a576c56315d92f1620d906290a309ac42845af8b5e2c743728b52944b2f142b5855f14492f16514856317891f363e68b670ac6284a5e0c5b315212ef62d985bd16952ee65a3954316c12e960918b7f16de15645b1485188da2142532c55918b9042e2178435092a042a062ca6514b203144fc4967974a2ee436e8bde8f7f259c3df4a5398da319479f8c5a8b5f1b7c36e8b0e8b5316fc4db445b991e0f24637415f82be116a224caf314a5081e08a84490b5e16a4aaa82072b3211e21f7c5b907dd2eee15680e9143d2ede6588c95243a33225dacae5006d2ece65a8c990ab233325d4d1e5084247ba5d3c4570da92e9637286df18f1015e4b9805705c50ee61dc932c86f7207c1bd4ba185361b42572c11515c9166e36980950202166c01b4b99a06a431490d4b418efe1df465642f98c320be2253c4a70b99266e2558f9688eb266c23a4b0d961a1b6c3718ba8961b2e9436f8c48911b22342ad85651879294e66386df17a50576274815d26a928b65298a2c96031c1c316940895fb1b843718bb291071bc4263888295f745d422685cc8197171c37d80ca9347268c14c45c18b82510257cc32701d52bd61e7864494bf297c5ef86db17b52bce37186db17a92ba62bc92a28d8b18d43624a5394a61b6c5154ad58c5a221492e86d48d8b040436280950da50ef61de8f7b299d273e3ae875b07891c563b289ce8217042c26b46c995aa2b8c66a46c582021b2436280db0e292b7e56f86e10dc62eb2572c45507890eee1dd83f90b992b8e36d86e118f12b86b4482ce95bf2f043728c508d5b1ab40bb42f98dd6451c17c86ce95b743c45694ad98dc653b256bca231452485451249f58b7627d256ac6dd0db631ca4b1c2e512c52b3630d8ac695935aa414d86d2908b211436e86e114f92b1e3b593fc957300cc22a962c956351243664405880a10c241ccad32dfa326c66a8c7910722f7c1c58b08955b20cc843803694f331b42b28c5494ef497c4f942ad855a002a41ecf6108611b5e37e928e893b127436b45058f2a141481a883c8e2b18cc3698f7b0e2929ce225914685fb0b9417e4a719d6e16aa416c3fd077220b434f4a6d950232642b38ccc94d7)) (q (ReplayFast.packedGroup 6 0x156e5af866f162113ee3b48f7509f50d663cc801313e2156c3cb85630abe2c9c2b4839506b115a6009855b0abe004c2b48b270b0f1dd43c8818117a605bcb54456993e22d2a2b1c02f159a30822adc9f12b15148601e80550ed2454c00987991566562c48288dd09f615ac5038a050cde285a27dc02f243e2dea254c35b10891036027870485bb1bf4a449261279e480447f40a38ed223bc47d89251046247c7a386fd2912028c2069261279e23fc23382dd0409023e04786b085530984afd42998aca0f2414c8a930e965aaa12ec6e10db629e207dc35b118500f601e87cb28ee03ec407882f093204b40e785f501b20d8a0e7c58709d2252496692090bc219a44938529039e14841cc828d05520972096c5871116180207dc05522a600f409684a901f6213c3e59477054e0e9c1c680130f961652254c11f0f9651dc00988c901a62fac6098c2717f62af4603877b0dba0e144d540d3823e1f2ca3b80130e2e034c24b883f050e0e9c3bf830b071a163c162929d0ab61cfc6018be3156a175c25442c591921da43cd891115761a2442b40d38e2e232408f87cb0026034c94e83a704ab0e341cd839d20720bec496412d80aa00f4b5380fb234e2d3c8a987cb28ee125ca1985c70ff500f602a9153007a04b43af80130ed209541ad884f141627ac1c485c5124a241445888dd0da2572c1e4813b134509568a9803d00aa04b43af80130e2e09542b18a4114661b443af95cb02560b1427d45638e2e1b442b14255a2a601543af803d0e2e004c1148568825b29a43af80130ed204b41ad8663140a282c4f58a1904c2171433e8f791f3e23741e482552b9504b6534875f002615a41148a070ed204b45988b2316162a1c95385c5122619f22b4ca070ac7572c2b48b3116460b1442f425584c24c4c56383c70e9a50fc12a44fb89f6034e464958a807b469c8a9805500261d7c55980d32d4e00f2096c563164d00f63bd95cb025600f442f412b8256572a069c0130452572c3bd875f1566034c551803d98c6086401e40d3ab96217c2b485571256133c09686b908061a6406780d301ae0eda096c76902591656ac58595207108a62c187cb0c02179411491d3079e0584015811b09ea0e624f8c6e30dc22e3a491c9f127351f5642782d68e0b098404d8d888d530e8c1c6903a81f32e8c07c466989d22ae20f0c01d03c108be11786688c6318c438246978d722c0229fc7cb124513ae3e4853e81c718cc539408989d6038a035c06b01111a4e20186968abb16d4a8344a58dba4aca0bec17d1019103635487d480df1b6c03743298d6e0ca213ec55d04f90876212840c83c303640f0418f92921a4a0bac5c3094903ce04a80f2822f386c08b40a5814a063c0ba408b843a022a311c7830c4512a61c284a8899b0c8c2664ab395b21b84371960495132bf437085cb17611a76b6a86e313f9184637696a12cbe10f228bd5c90d3a1d8425b86110842145a500cb6d23ae2d824b9cc3d17fd215e55990bb17c11c5e3708856854f0e241c08a8880b74a2438b8af880af0a9c4b9805b00ae007401091e514021d8c9ff91c69403030c500845693e30e241c08aca91870e241c089f08da31dd4a9e437d8d8610ca036c62d0a5a45fc228910d01d500363ba86ed226a01b418589c9001a0afc368966f11850036a46820d042204740ad81010b361b3c0f6800c80db0a9c0ca837d2bca12840364c558dc2186ca448299095e301261ecc2302ee302a600c58b0d552f4e3ba84e70f2206044068515082e2f1e1fd83ca978b1dd45e24aab8eee23aa515cbd314562aac2b08bc6978b23ac5344879965a0e1c58c44d189a221e25a7cc55169d2eee05d936b0e892b66afa8ad91a452ee63ad872d08d9184eb8f861285bb089c16e40e784a6039a4a2c6fb12892b8627385772371095e3ad87630ee60d440b7817b04ad26165c89315172525d63e5928912bb160c1cc45df8ec2261428b40b981d64b6417d944b0bbe02e2480d28905f642aa466c11f024505be3b0816e8a4f4a0418a873f0a4d0196332816d00c9060e0c184212cc121ce886815112ea082a355c1512cee5232118c4e904610b8e27482e30e9102e6ac880b925cd125e35584970712240242fc0fb2b151c1619187048de7139c2bb879103025332234c8730cc110ae8b9841680ab0fdc1ee805488171da43bd928e83d71dec3b4928f03d6316c81c423192ea29c20f5c85f0dfa19620e0c23126ad015659a862707ee4ec49b986e922a61e4c0e0855700aa10fc2059597084a4ea421581eb007e222450f800b075e0a9451f440b8f26454c02a843f0382155c59a862707ee4ec49b986e90ee64ea421283e107a20f2c234840b06da0ebc10d8889007d102e2ab86270ee61e4c5dd81eb007e07dc1d1911f038507ae2ab960d01d32334ae5405583822cd431383f727624dcc37491530ee61e4c02a95970d7a4ea41f083d1079644d455b803f0f22317c1a840bdaac20eba02ac62707ee4dcc374843f08d2015416a919301ae1adc50f405588d2454c59a81c1087e0fdc9b986e92752102c20e842507c20f4409187732762189c1e5895d017a1ba4aae81eb2d8a1e4456987930ed21dec50f80e900163d5c1a88fc1071a1bcc02a95e1154633bc6b888170dbe3644b80928e92bb0e54490d22d276649ec9ec834e88d32cd40e083f70857) (q (ReplayFast.packedGroup 6 0x1c44ac448bd82c225f21e9c0e307a6112c161847a8c8f27142b289bc8a7b13d41fd887c895323a44b993dd0a7a2ff21b8c77b0f36243c7a3891106e2236c3b59063044e0cbc5ec90571885066e0cd835b132a27d44fd446f8ef6004c3c9803f0f36246446a890f1e8e2444456958b0a1a154c23784a903aa290494c8c168953004caa084a910751436197871689ff22b436d87a70f5222f430d84ff0c8e0ccc28644ff915a217446d876b0c9a4f5c19684ff120d232663f8c8d1187524482b48bd99662c1448d8c968aa7308460a8c09157e173c2a9921c913b004c3cd891111b6487caeb8abf070a55045f64717915a236c90f864b2bae1d2c1c483310a0e2b9a254d4b90ced110631b84a90e2d0b3604a82cc87e30fc422048998f36244c7c7883b1209208e31b864d0ca2186c36d8be48d9f02cc8f088230419129e25386ce911f50e4a6c8c0491171bacae395ab08960cfa442c5eb0d86099479c42098f961ddc10490de90df551408b42cb96b62d845ab82cb168d18ce22583cd0c665302054c4c901512076482946b158d19de95389170fb6239c48888db0ef6186c90f895929124f7437e86790cee4d74813881c90b353647c74857842208340a09590908b1bac57d43bb87fa0eea419c6c3080210c2411c11d2b4d11e61068479088a07b23fdc421084e33fa3f3ccdf19ad1d1607583c329511c160a694e68d5b2fa45f1822517cd1a6601a93f08cfb27242cd459f948e2fbc61b43718ed618dc0838bdb044f0e0447740cd982230140668bf884073d549704025924a23143d68875104a23bc49881cb047a0fbc1b8859f0406089c1c780248cdf2a441c28b3a8bf72d845ba8b7d0bf62a6232ec1cb0fcd0b7e3e582d912521d42052c6f123661d5c0529150856f4c4c281853681973f4c065925683c3482c2c185e481871dac3718261056d000e31686eb018618042268833110a000c05f82a5006e07842b683c305bd18d622686eb0f92131c3a283131179030e84380c285f313a422684b92c5a0f1c01882f90c91180605883db25ad0656a86894525a1030e22680c3032a1d8405245e5889a1bac274912f07ae46b4b08822d10b117864df85bf1781175e2eb85b30b722aa22ebcbcd0b7e2a9a2cacaf1158230746058c230aca22642e587e703e2181a2b4c569173e0e2c562456987060e1455045638dc22b1c7bb861b07922d7a2adc3c7181d14f66108177181113ee13b803c82fb05f4300446b8276103643792a686e70f2428542318eea13a43f2873080af18d4950403d80aa015c8a9803d165a0e2454a403d80ae01548a9875f007a0dcc427823086e7015402b91530ebe00f48d38b4f0463004c2d48b7900261dec9a78b5d111e145202bc23122a6015c1accb2307122a2a19acab5070a2f8a02bc01322a608c401e805505ba0dd40bb833507120a9c02b8a8c866b454c1ba8a87164a0e1402b8b2085bb4f245954299951a0e14356423186b200f48a9879900260b741188563169908c601e82dd22a61e641ac840d0532004c0bb846b06b60cd43b4958b11de247c4db855711f621c427d88cd0a7a0ecc180910d111e2a3caa08119167208c414a831706e6072c5b2453d911e2db227dc557002605dcae587cd14321dd427383b325460c04316911f074511ae009958b136e15ac2ad8a0685330cd401e840d06b2454c3cc801305ba1da45be8b2b15260d6c509958b120a23bc46e88af11f60a645ad846b16ce550408c8b3d054a138c3988b7088d7223c5094335881a0d6401e91530f320b7402a84fb066a2c8c5878b5306b60984505853d2bf90cd602a803d05ba454c1ac840d09f6004c0bb87990ed2562c4778925136e155c2b588fb113a15a42ad83351626223c58843358ed2249444e88ef11f6241446e8f9f136e05dc1309313158e0f1c30c874d066a04bc50082e10df614643b48a8d08d629740ce45698ed228145038a1913d609840ce82e108d60a5437d843b25ed13ee3cc80130ed200bc58b8b4d16fa2cac54995fd06b6155c5098905158e3ddc0ce8f9f0e9a0f1c1e48295066a2d6c916812f2412303c59e8b7109c62d9a206d1a705ba0d6401e91530f32004c02a84fb081a158e591835b2b16282c29ec5650abe2d1c4478b48881b004c02a803d05ba454c3cc84fb02ee0d64ac589b70aae14f42ad840d0d72223c0278b130e0a2a3a206c03d05ba454c00980550f3213ec0bb83592b1626dc29e855b0aae2c4454686b90819156e592888f164d14f634b87cc89f71da40178b17169a2a4c0ce82952b390d6602a884f234e2d3a16ec03d00aa0d648a991a70147213c3cc8013055e028c16e8013136e1da4477877b2b164d3c27d852116d614545af4521926223ec29e948889f7004c5b6851511e50b763b4958b11de15ac47d893105ba2862051c79909f6062c5958a93169a2dec0518b7c89f71da447788fb12622cac5be835b05bb24fc49d82dd142d0d6601e80550f261da429083592c8229a48a987990ac6562c27d85650abe3dd42ad85150ad1158e8a9805514d21e4cb2085632b16157c2b28769120a23bc46e88fb164e14544b9865d18aa2fca28ac1812376203427383fb07fe145427a8587270649f44a4817c8b0f555c7e4829286b3148401e80550ed2454c009879906b22d3cac584fb0aca157c7ba855b0b0e15a6589866f16d5) (ReplayFast.packedGroup 6 0x154a19ac0130f362444421871711390c1e66588c319650bfe1e58b9885db07843f942cb8a961e3c34c887b05060f2c068828f06aa0d44ad782ff2c11014e28880530a3100168dd880d094615dc93e9557000a5832162c72d006d0a263c78fb306321ddc19a40878dda021c8bf42858632051c8d5957c809318dc0248285050e4704410839d0c2103ee36d877b058a03ec42f42858f2608ce8d386c2844715ec0c0839f08061d5c3e7828f056602040e14219914603aa10bc77722a60a1c16490de800f02c41ed8006831f1e4418c833904ce3ecc4e9833b05123f5c1aa41198ae629242738319067201743bb831d15ea12141fd87e305663fec41e40f383021a64142848107963f5c7e04049a34e1e4c31b86c3009203cc07bc7770632454c1368267092503ce07980f70232063c16995270df200f20c7c0f3023203a407b841f0db61e4c31b86c300264a9c48b87db00da55040c780038ef603a426a800320c60cbc5438385164101b6074806c82331e4c31b86c30092100c3c7857309ce1a142a881870232033c06d80dd08c104669c183cf07be1e3c2b9840309ce15440c2851e81ef03cc20f86db0f26012431b86c30026097c9bf929f0ef60464ae5906901d24a9c10c891111b622b4aa0823323c2000e07492a71222236c325874b0c5a1bb44878f47118222b4ae584d5000657ec283883b0662065407b4119a53e1a6436184030f1e1dd4897857309ce1a142a8818729f2247402e84b727061c6413d92dd083a58e414785f1209e145a024c22322a6088c07986370f261b0c009841f001a046437c82d301e6004c3e686370f261b0c9538917083e1e3c0ff8223001a046436d87db0092063e367852480931f34953841f0232243c45a877b2b961b6c26a866f2b16000c024832f107e1fcc31f8191042d04663e6806da54e244445688db2b96107c3bd82190db61fb4119867d1645003636d878f03fe1f3400992a7122e1f6c00686f907ae0b4c29284b90c5a04643f982a51fa21bec99f852d016211f43a182d4801b1f3401e806d2d420032036c7750b8e1fcc0c784e902b61f94437400d807a004c7e886fb0dda59bc4e4800d27760a8416a80ad00d9088e07986370f261b0c3c782230eee0c6413682671f660bb41b281472afa0a44183867f000a1d9c26c82cb1302120c37c841d2b8d0b2e3c98593028e04bc18c87770f1e004c31b896b086249c41658e1b18910b2e3c9803f254e246446a8911115a313428382ca86cb0c643bb878f066b0cec4bc9427024219fc3b342ed84461e4c07986370d86099c7d995f72d420c643bb83770c89088e12f80f30c6e1e4c361878f00264dfc94f877b0f9a4a9c48888db115a088cae590690d1208cc0ff91e10cdd08ceae58637109e1fb45a6934f0c961d2c28383311645088e07986370f261b0c3c7929f0d324dfc11187192afa0a3c02c827a844703cc31b87930d86004c3e6891d17521fcc92b8fd1071a1bec9d2966e81e718dc3c986c301e6100c2bf818127d6594c43e84ef09e613c411087cf04660a3c11182ed0df20b4c0b883c301020f6c21842ed807a249c7bd927c84470a147bd85f081e713dc8a986370f2613dc1b285a70df2062c361878f055e048c08981ef0166064c10787fb0f6e0b4c17687e70e0a070c465817f188a0f0c21e847901e60f341d841138df21e3c089969706420ac491693b3072a0a7c1518353078605ec9ec88cf006e0f6c1cb41138df2062c00982d30cde000c024c4d502461dac2fd958b0c7e0cbc41d8841107e012419a80091f221dfc26d86af1132495c2598113044607f47f445fb824617ea31fc4d50246562c197883f27720cd22d3c6f90d86162c1f2c3d71f8e571c1f2850f854a18c21b2c4f70c6e1e4c361803d0a1e550494480cd8c6e00f47de87ed0026048c427876b124e169c33e92a72b162444487877b106622b47a3868923ce03345f08bf50c7e415c26d8365120d19f6197958a8b4f1fb401e88e9025e1bb49dd867d0b4d23a631b884f02464a9c48888db0c961d2c4568507106519f6376955f041615b40ee867c9067048c953891911aa0b2a2d3c637109e048c953891111b6192c3a586190ca2246446a890f1e8e23044568c4d2bf6169c1e48507169a0cc40ca8bf68b4f048c165450f8b1623ca27bc6370f261b0c47484f72d420c467d98311079a112c07182c322e113de47486f9031618dc3c986c30f1e0abc9bf8699253e13dc091804303de02cc3fd87b723c21c1410687e70a1e09ec0fb85a700f2107423d40438c6e4a7c9bf86f904be1e3c0098e410cde48b4190938705620a7c161804307864ed2337c1230df218b4001866f0bf71b6c3bd879b1222246445688c111aa17ea337caf1024657ec41d92a71222243c46d88c11e8e192c3a581950cdd13de94f86990d861e3c2c588a707ae3f1c27b8765049a0a3c91b8723284e0d44567839b01d60f0c41948e98c6e1e4c36188e911fe24ae0918fbd0c6e4a7c34c878f0026249c13d83cb051e0d441c68fd30df62722493c0ad029a084247fc8e90533097c00995410c6e213c5698123053257ea479d48d291e1094ab18fb091d318dc909929f0f261b0c11886ed11d1079e9d982b103cd239e316877509ee239c28748e98c6e1e4c36192130d32162c3ba878f10f6152c13d83cb0ece239e126966f0daa))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac31b80b1134202ac00a80b1010a469c20f86db008a004c001806c81631be4164803c810b012400a80ab008a18dc0068085225e00f2042c4e70eea1e3c34c891d057a1f9413d944d052e0212006d1a7002a02ac20f8301008a004c3e692a7122e1f6c9ea86fb2cde0af400640ab802a469c0098637016202ac036819326fe41a48f040aba21202c42c28049008a02ac060c78f29f2100c2b9815b096e1a7c14783f0815700542c28049234e107c058910d008a1e3c00987cd0c5a152405585f30e9246b422a87188163011400a91a7002602c4021841f00da1b6c001d5410005010e884804281631bb400a80450b0a0304066803d05aa02c431684e70eea557445e8470819b18dc48e94f8818300540248045234e107c3c780130f9a07fc31680ab221a0b8a055c77b0f36243c7a387f30bd63ce493486fb2d7e074a022c015234e004c0228301083e1d4c3be80ab01d21e6c48b87db0dfa4f52055c015008a1d4c30d91a7083e0c0400986fd27aa23ec47e88db12264dec9538059878e4e0c3e64045a212004c02c80450326469c00a82cd00da1dd43a9841f08820b3c16a80ad0156146c3c884e70cee09642ab83f081571bf43e68fd10b8e1fcc152886e808b00548d38013083e1d4c36d80ab01d2011428d86768157469c00a841f00b200f43a98013225e1bf43e682ed1fa1016600a91a704be004c31b841f0d324a7c3a982030aae1f34074879109ce14a417f4045802a05940cd8049234e004c3c9846f007e164c36d81d51bd9010e04a809105a1005600a804312520162021c0430f1e005402487cb074e0e741438637253e0b242a4843c80870054021804500b31c8401e404592520052021c0150f960e9c1ce838d050e0c2c187830128ee469c31b825f253e0b2416383631252010c97387b50eae016a021c11f0f9651dc009863701a6213c28282a705ae25b42b18b50802b012400a81fb00b2010c00a80c1024603cc187928900920bc40f7878f03160abc00980cd0df2083c059870523c201140da811301560d4c1fe83cd260a1c52089c395073a0dac42b83c306fd01167518eaf19d2367c89a80452b6a3bd2066c30f0c6e012406092890f1e469c0668321072a48b4158947706a6206c1d587af042210044b581b518a503ce00a804300b2030494491a70746064c1ca80cc81834a24a4680ad01820afc31889328183162c1b24059802a01240fd8637002a010c4958775291a05447d880ad058e0b0caee910d245a56b43f24043802a01240fd8015234e016402181130079010e02c8015234e010c14c40ab8f1e0f2c1a88353051e1a32042c62d0a922e9a02cc0150b16016401e86f907c9016600a858b009218dc94f807900b20c3c1654079a53e162c31e82cb049a48da02cd29f0d324dfc2c582310f1e016404183a9038a1ec44734059a53e162c1654015802a012431b80590f2206042bf8079023e58340df80810a7a161c1ce808507424a24b9b88a31ea2023e2bf81810f220ffc45193eb0eae1d9424c896b085d02160c0857f2c1a020429e8587073a020c3c88585075203ac3d882cf114649ec3e74079a53e03ca02cc015234e0164042808f061602ac06086f9041e0b4c93d8723087a0f0c2238078818318dc3f687d48157023c18080130ef60054091879b122e1f6c36d872b095602ac37c820f01664784382852500f20b4c106927b028210a439182a3087a11147e540ab80261dec091879b122e1f6c9ea86fd0fda1b6c09180132b165504208408f802a048c8d380130c6e0e8c0c9838d072a1fb442783710951021600a8123234e004c26a877b0f36244445680850602023c051ca9916622db448d8b60811f004c3bd81230f36245c3ed86db27aa1bf43bd81230f36246446a891112260ce2042c01300b21dec00a81230f36243c7a38911115a469c26a910d010a232454c8b3112362db2042c4d500261dec091879b122222b401e86f905aa0b3c04280ab11b60b4c05180c1078e023c1ca829f0e8a2482047c6db00261e6c4878f47011e3192042ca9716d62cbc48d8b5e80b3469c31b937f0d324a7c042805906160b2493a82bd0e4610f44938f7b04a2002a02cc637234e0ea41d187b10736016413d8251049a002a042c0130c6e4a7c3bd801502461e6c48c88d5121e3d1c48888db0092469c9bf825f09aa0a640518b870c36487c042864d061649d415e82c7078e1c8c521840901020402042c8c1115a236c3bd808511920f1c27f8c23182e173c302899b0b29028e00982030669023e19782dd297220fa042c64d0c360c1a00ac5150092023c0518085007a5234a47815125561c749d08fb1057e13b40bf8014810b0c3c2c587750df2229c7e383d7011243ec89a80850441028e2c5858506ca00f437c83d70c7a022416790fb04a6014a047c049234e18dc12f8699253e1dec1ac884f011e0af4163922d291a1e64051883b054e22742af883e811f012431b8699253e0d642c591a7221a0d9405181b1108248b49d9824d011d06c602486370d324a7c1ac91a70b160d940518799109e1dec12f80130362080c44e8389152d0d961d1839510e50d662c583d70c7a43ec1258052836318dc34c858b0092469c05181b10c6e02048bb827b049a43220d8d0fb078e0d6416e855f095e06c45b543358db61dec19a4339915a1dac42189050a1a) (ReplayFast.packedGroup 6 0x1a242b44009800618dc06b800904ee017e494803c8013035c004805f119a1b8c0018013254e244446080e30a8e032c0868b9517222a745cb865d171904365888b1508d62a12065c0130006038c2a3863704ee00f427780cb237e58441c685e92d664732071d2a712222304456877b01c61b8c36c84d50c6e09dc01e810d17222e4c54e8b97130a131c9dc85cf1f1e0f1c7ca8b9503e241aa086c10d167d017e06b800909aa000c31b8277007a004c02f81230a8e125c0bb8473005f1dac48f88bf2bae24c43cb802f16b20ccc7bb8ac70a0218643a58b5b0dd606520bbc0030246151c24b81810f221e5c2ab84d50c6e09dc01e876b0a9e171ca5890390df60e34adb8308821b2c4409d8a8480bf035c00484d50006004c0b8400981ae000c31b8277007a0024a2d80e2801318dc001800501ae09dc01e801302ee1e5c08685e10012017c58b855f162500262ab863d0062022400488a71f8e0f5c3ae81e7092e40e41c6822129b605fc567828f051a58ac1e1800708ea4c9c87d405f8cc6098402f81b1825e045a0d3c261022d05de00180d7002604342f0817186ea562a0b1c1e10079043631b800301ae09dc086415ba922495a0abc6e30db618dc5798b0d1792582c5e7410b95522a7c4b08aa512be042a086c8a10079035e39080d681f7043407584c30629035e001801301ae1b6407187c907520e9ca3b830d06260e341ce80eb0e3e03ec0ab81230f2206047ae88a282af1b8c07586d924ae3f4c54486fb088e096a07dc00301ae1b64071871f0f920ea418983a7073a0c34075838d00261ed43ab815701f6048a0abd2570b8e1c4a071c6e30db62c7206bc0030026035c2ab879701c6048c0c08547037e04bc07d8113005e11ca0a8c181073e05c414787ce805f18dc3f58117005e09842a241178ed62072089c7ab16b216cc2da8b5a81f7155c0c0960d0f2207642a785e701f60e6c5a140fb87461fe4aab40f383b213bc10c40e382a2484435540d78006004c07d877b254e244446d88ad1182035c089958b01e6038c5ca8b91044a2e5a071c01300064a9c48888db115a1dec089958b01e623041c186ad0a8e038a079c38701e62c42089c3ed111e1eac46d93130a6e2d6428194ac81af004c00181df01ae31d2085d2a7123223544878f470ef6415c2e78837071e3e3c30296132875035e0ef80130ef603ec00187ed1696000c06b8c5081f7000c07ad4d5180103ce197833125b503be19093d081c717ac00992a712222304456877b0316025c2ed835d0012219c7e8925710ee0bac1c982130bda087c42c8e430d5a306c60282470ab9035e3d58013254e244442588db04c214dc325812f0c32084404c82b9052a02fa069d427023655f2066c6e328f502c646d853728a24c4a04bc6e3070e0aa2002d12f1f5e484c3c8817d007a0bcc0024085a5ae206405f406d8f3657ec48885e111b60be202fd0631eee155ca7f40498dd611347cb84bd0b9a1d84b0891bf045a5662003c0d709921012001c007042e000a021c78f091a20b200ad15304ce3ecc02e8962800f000c8a98fb300ba004c0038049012600ac06c80db01ba00540b183491322261c0bb8982802b000c8a98fb300ba012406e80db012e00ac04a91a72bee010c05880148093000c003804900be01b48d3915304ce3ecc02e9541010a1e74055c3cd111502163c9915304be3ecc02e8777002618dc4bc89d30ba20484335818f007e164c2f588851e72080c121406d80be1be400191531f660174022405f800601248d3800722a6099c7d9805d00da1dec04281470f3a1e4c8a982671f66017418c877700261bb408094bf077600fc2c9879b1222236c02f878f1059017e18c8777297e454c12f8637121a017c4118675078e273a042c0030f26001c0368049234e18dc7d989790242434c4e983190676454c02e87770dda19ac0c784170b261d6c02f90fb10021732036c0030092469c003915304ce097c7d9805d06321ddcafb831d02960b9408c8af50dda004caa0810102120ddc33483bb0ef205cc1e2843b0216155c3cd891111b62304042921f0cb201b2042c6db0dc2294a036c5eb2bf6192c90f874b04ca166473c925706d23102022c26707a60c72003c6ed0006454c8d38fb3028601740038095012e036c06e8015a2661b4a003c003234e3ecc0a1915304ce0174003830b057a04044f981d10da9001e00191530c424434003800d879a038c22582c3054211da003c0031f7a3ecc0ab85f7002601248a98267001a18848d3814300ba0c643bb8101000e00543c78087105a1bec2ab8fd507450056aa08fb302ae3ef48a9825f0026524400a925704ca40d4121401584ba2234440838503d500360a1805d06321ddcacf840f0911001e08a811708aa166c3eb83452c9a4d52001c049234e0054001841f000e0a1c24892892382155c1c6839d087a4f743a986ed0f1e1522003c015008a0c3c00681650092469c20f80030f96004caa0806d08b203d4671808519ca5a0466c80071ff5021615790d7058e336467081a701dd01b63e58637007a03ec12f869921ae04ac03787f12a5a1d4a022c287000500363688003802a469c009800d00061be403640038156005400680e90006469c20f86db0602004c03692a70166245c3ed872b09561b3c23e400d8dda18dc4d08003001a012406080448007)) (q (ReplayFast.packedGroup 6 0x3a49d99285136a066cafd402f8006002431b801b005a09e48a9802f00122524001801b004a00ac049876b01ae4ecc94486e302c24a84020402f8c6e000c004801b005a09e48a98009012600949d98003136a18dc06b929b0dc6004c4a4802f2b1601647bb404180820d6c4b289bb1386138c4e04041929a253c4a384e3127100be017835b129e16cc4aa402f938a16cc4e140258012006c01680030c6e09e402086370006002400d802d04f2024c00993b322a6009402b801b005618dc0168279007a13544bb86e3136a2ab4ac5802f0c8d015e9448008804b002406c80911292523437986370006002400d802d04f2454c2f089770dc6024c9d98013131626d43b580252b150106944805e804b157c4e689df09c625ba004c0030c6e002401287cb00ae1b6437180d70632454cb0e80970ea218ec5e283d70081025e7d987cb092215e41424057804a1f2c0048003002618dc057831922a6097c17b961d012e155c3cb84910ea2015cabe86130eba0d3c288838d07360e741e382fb0ca2183c46c85c70fbd015e8a9882700ad042e96e80fc810b454c145827904a2587417b83190eee004c96e86750eba03f42c1875123820c9c1c6839b05f6021207ec7cb0c260d3c1cd839d073102be01287cb0012000c31b80af012e155c24882770256481c01e40ef864204a2057c0250006025c2ab84910c6e09dc01e87750f9643c204bc003004a004c14391c1071a0e6c1ce80fb010b06dc92b406d84c2281a028ca31146e27bc2718a38804b002400187930c6e009437180512bc2289404b912f0ad62bf2028c00300a2009436d87a70c6e0a2c8a99359245a004c953891115561f4a012c05122a618dc001828b04f209449ac922d2c3a0bdc413825f0eee0024009879300da0094af0803f0b3e1e442118383100e0e340428ac70816186c37d80af08061e32042c79702250096001800900a20a2c8a9825f0c6e209c9ac922d04f2094403687971f6604bc3bb876b01fa0214012856b035e1f345498b3d07de108c5b840258aae004c3b5810b158e3ddc077874b0e9a0f1c4fd895112a6292c01296688217295c4e889ec81df155c009876b158e3ddc3a583c724124e0c1ea94fb0d96299c11e408580a2000c07e800900da1f34897879880db01448a9863700060a2c13c825126b248b4b0e825f1f6604bc00480130ef64a9c48888db115a192c328874b078e01b404285071622176c59b40858026044c04287ec80db004c46d921f0632000c07e80ef0f5601b43cc40ef802657ec414878f2cd5025e3c98a252bc244bc56c40518006002402886e301ad0146028800901d2014400480030026025c0cd8170812f025c5958051012e042c44780090006004c07792a72b16244448c88ad11aa04341c1815706422ca449b95ca821b2e440868b9482af2f8c5f3810da52e068c8f940ef802628d451c810d254e13742e580ee821b287451883832b15042e0ef809700a2000c009877b1695025e02880090006004c1ad810b021a025c5118a272b160cc4206410d87da313413092a71222243c46d88c10a6e3d1c37593130c96140c30c874b14b2065452d410b80a20024001801303be042c04b893d2b15042e1ad80030216288c2dd8a2882170d6c009810b14b64a9c48888db056d042e2dd95ca81c709840669509022d0146004800301c604340288a3b0c6e44bc27d4051821a038c028800900060d6c631810b01ae155c0098261019a045c1e3812f23ae1f32085c10b131e2a4a086c0e300a200240018013021a517c0b8411b8606562a086c35b18c6046c08685d72b15046e5498a6f0b72562a086c0970b6616fc4fc40e38012000c3c980e30aae046c51284e723a6144429481490012000c3c9810d1449046e071855700a20024009811b06b60e1c1308a1114261f342d981b123a5046e2ab8a3b09ce474c2888529029204361e7851e82171e4c2d98a4f225e1fa2071c0510012000c00980d70162038c5948b2b0b6631d2071c35b070e562c50885b3142502c63ba8321072a48b49d981d703b60d5c93d878f106a18b434a405189d21dd400480510aae47bc29487cd0f2202c412487e10796108c08d95c5108e105a058c0030012035c028855723de04bc90483c70026077c90580b081af2c2c1ad8a04816302c4503856b165502c61ad82612626033447188650b02292c2de8a4480a3000c31b827702c6004c00492a7122213a400181df0bca02c40288c74816302c43b580cb98e22caa028c05106b62e5c2de8b8e80a328a42de8a208013000c009863700123ecc7de91530516484c09793592c3a48b41408051238224a42fb80e308360952028c0030c6e00248a9961d0e460a041459359245a209c14182511f66050c9098fbd0316004c06b8af101961b643718051254e042c48888c102ae1f2431d84d31591032e00480030c6e454cb0e8281104e3ecc0a1921301ae13e41459359245a3ef4578828304a2097c3bb80130ed6032c086879700a222041c592410cd62b1c37d861b04ca52c2086caf104be004c953958b122219ac46d921f1051035e00480030c6e454cb0e828105164d6441382831f6604bc909801301ae0c14071c6e10dc61e9c31b8adf27722eba06bc0091f7a000c31b91532c3a0a2c9ac922d0502209c1418013060a032e90985f702464a9cac5891111e2) (q (ReplayFast.packedGroup 6 0x2a6c5bb828703be47041808063968a0e3403141cd8b06036e2ab80110006036c5b18b3314362e2c5bf812b8db6049458f812b032f55045a2412b8db616ec09c876b0702089c366848b11a2136426e83c707922ddc48a8b54824b09841c3853081b7155c2b980ce81b312cc2d140cf8022000c3b58b3314362e2c4d68b6f16fe1b6c06785cf01b22a6c06e8b45070212945aa80db0df20f5c05985b308f611345bb40db87021e0c2e786db0ed6089c48580db024a4274a03903b025652c422e88df0e9612cc11b82eb047e192206ec32103fe48b41ca878f24f60dea06dc7830b9e0e041138197280d03661c4856e819f00440018b1f070e2dfc5c58b6f135a286c3b585cf094a2d5406785b303c22dda067c7830b9e0e1c36d876b024a4abc84e9407207604aca58845d096608dc175823f019900b61c483811536077c5a2401ba13a4a548fd92470baa174c3808fe6802357a4008802d012a3eec2c6801112f606dc4bf831707021f143c5801b23ea26444c385bb1316136c3e092c1134e227c4cf401b93223eec3e28941019e006c7fd80dd01b603644a485750f4226344c592e50b920912008c78b0f86004205dc31901763ecc037826722a5065e0cb88b6812b07347d940918166215a008c09500223eec3cf8589084e10840488cff0fd90256af4809483a706ac19889ca812b004404a8fb322a6099c0e6c3190f161f143cf91f50d7601ba0c8c1910346065c95e921c8323136c3038fb711a60644a7840958076004404a8b2b0f161f0404a8fbb0aae1f148fa92c116622c9c5928a07165e136c2e786fd03aa0644a9140959f76155c3cf86a50f8a47d40db92c10f161f040e68b6716fa2d6c5bd8b3d09b61b6c30d8381012907363e291f5036e4b043c587c1039a074c09c81d59f76155c3e291f525821e2c3e0863703aa213c4e58b6b16da231c5a441d58ee23d3a0e9c76b1432282450786db070206aa0e6c76b16c22cdc5af8b570db60e04a3941ab8b9e1e0ca7141a1860a29a20c4cb13163a52e458d416789ce1f940d040bb8632040405d833d05ee058eabe8fd724e60d4c072818882030c648a98fb302b2051c867957c81cf1d9419183250a52144c1f881608177118c037c06f294e4f0cabe406f86a60d440e6807280233eec2c8801080c707742c04051a85229a2008c7c50f1618dc008831922a60bdcb0e91f52af900ee2c48fba80231e7c360801080730e740c3834e802306dc3f592c1002100c6316856d01d6127435140119f761e7c0089429084e18dc53487c50fba07bc13b85570f161dc48fa8589085a108403789d9147e00c40b1839b062a041403695ed0fee00ec108816700721dac2a6805100c6065c0d58d0880c7282c1e48a0c80a3014473e84671af100ee01d8da5025e18dc534806304c22c940138b2680db01cc108403185de2054149801f0062510a031c63714d2075c5884051969a501c5a4403b80da2812008d2c100210076299911e80233eec31b879f0b120594210842d0f8a47d40db82770022007c00e8063007628fc29585ef2b2a02ec40a81892bda490201dc78b14ea55f43b180e680233eec3cf858902ca1054210842d0f8a47d40db878b0ee2000c4ec852b03a607940c48da5074e0e341cd8315020a0144191801103aa5b54221806d1731004631b827700022b5c01d806d1a0236fc00896371b4d014631b816503123694516810104ee1dac01b8ae500a1074e51f85ef1f7618dc3cf858902ca1054210842d0f8a47d40db878b0ee21dac018832515b60e9c1c6839b294e0c5433a95ed01da04148b981f10d3a074a0f8c27703e24cf46eb8dd51b9e376c1d682e883e335c440b8cef2e0236f20e9c1d508861e0436b40e7a2121e2c0e9832301ce55f20e9c1b714ea0ab407281d283d71ea4353921f0dfa40d490d88d911b60b9c7a388fb279e1c9c39485d5109107a6a9780be83cf4ecc0e38003070e0cbc5eb8aaf17be2f740ef92590dfa2f446e188d883bb218442d884d10e20aec2cb905883b32f445578bab09c62f2a0ebc0271625074e1cd816283a330342c08c3a838317ac03841bd864a570a0d8ca63191e08e4575414f889a46fc2d6875d0ec21d94ac9814f06a501c66518dea80b33bec6998ed11e0e5c0c758405183d201c42f58da506c2299c0288867100a016419981b0836f0c841ca81bd276506c673f8e491a5a4254706419b88a20f3ca6b4163aa9e527a0abc6eb02c6055c02b41958dd60eec22583c482ef17ac6518f3882e315c4248822882c71bac4228157ac220774362412b924a4ac445d81970a5d04a6ac981c1005504963b586db28e5044e3b58f77120a0ccc46e88af134904361c3833117ba2f5c5e58bdf0dfa48a2083c9dd17e20e2456840bf817e2e741c18bf0817f0e1c1c08baa815f04ec2c0409184fe2b4a037c125020e024403740978dfa4a5204acac706661b32049cc2527323032048c7b304c22eb44ce8bbe80bf0a8c91640599b763ffc6d64057a37e0c2405f96110fae08b4291404198ba31bc6198add2c16319a017d6e31d5900ae2748a70804b1bac8df844d094d00262c580e2800718dc0018009005a025400d802b0122033c06d802504f225dc01791532536059c0209289007a250c26580011ba20c5415a4041802600bc0128009000625dc3718637003600ac049929b02ce) (ReplayFast.packedGroup 6 0x18f200bc1070c6e09dc5bf95330d4a1dac31b804f0f92033ca9a8a9b008216fc01788b317762494462802d002d00be2df86e70f921a943b584c70c6a1cec2f58ca30df61ee4a5889310dc6190401788ad0ce22f0a020c76b0c6e20ac2c580c111662eec3d68905124a219446e88c5002e48248f783c7025e193a00bc1d90bd6328c00b8040809f54cc352876b0c6e59045a28a5f153616fc3d6892510ca23142c0812f02762d8c2c58231114e07642f58ca30082013c00bc09b1b0d002600880031666005c3e4801b0022000c00483a90fba469ca3b830d06260cdca9980bf00ae18dc373829b04b6114c223849500fa22cc39d8ac71eee186c35c8c7680af469c07a4009802e006c0088003234e1daca998191012e2f5c57f8057001248b4a2d8295033a31ba02bc6e315fe01fc647813b034d00265eb86e3032254cc004886d00e900263ba8bd715fe311c37181910ed632ac2718cbf09d2015ca278008812f0644a9987c90c6e025c03f8099245a0e5414a8131074a0c04061812b014a22ca04cc07f032254cc31b811301321b8c4598aaf17562f0c09281350b022f74430885b10c6186c3c088df117e1f4446a864d0cba13641e384fd122a2f4204cc117158e186c34b8098826b1ffcace8707088e3d5c275872306d6555a089d53302261b8c5578bab17962f0c18b8134822701fc0c89533022e2b1c30d80990d72033a04ccc9902762c1a03ac1171eee04bc2ad4057889a015cb0887ff0ec61d6c21540178006004459980172a82004400180990036005c03a805f0022000c0d1801b002e01d402f800300222e2c00180110ed62d8c5a28381044e1eb408988fb10ca0f1c1e48b550a4a1a1c8f0405fa91a3ec405692ab05ca017c0d2c5d92b5901d60088003013201d40018011003606942a38395026200b603f8a9b005a2d8c5d28b6f0276009a0d2c011000601d400d8a9b0022000c03f876b020e24144578b7f16c604ec90e811f16dd01d60018011002e006c04c80c100e903365bf85bf1535026636d8b8a80eb0044001809900ea550408340758ed6575c08b8ac71eee249447d8931025e18643a3874b078e231460791e500ea03340cbc395026324843c78390819b303c8f28ca30262033203acaff15de2bdc03a86ed128a3cfa098cc0f23ca328c49288c5032e04c41d988a70081065e623823d197d04c618086a881430d844d489ad153659ec43440998022062c001832f06662e2c1b08a9b10d221ac81887ef032e214c3b587ad10ea209447788fb16fe26b44d48263055e02648fd8729076612b42598701205e028411a81c904010266180825f055e1bb491a82d506de026486e8204802f005c008806380062cca00bc06300360044001813103de005c3d580bf070e079c190854727660e540ef8bd717861e3c5e581c706a62f4482a85590f06541200bc003002254cc31b8a5f0316005c0d1cb7f0b762d8a00bc117158e3ddc025861d0c3e0d844d489ad16c621a409980168263018c0018011032201fc09841919aea519a098d5330c6e297c09841358ab205d2098c117153604ec5b1412b822e04965e1813b155d018e001801100c62cca071d4fd28c1018e00d8063245a0e54071948d10360e8a071c395245a0aac06d87311241036e190878f0c5a1d241c84063803603d40018011017e006c0c58062819b312c584823d19850306a3088a1289d018ea99863714be0d844d489ad16fe2c7c54d88690b7e033408b8ac7009604c430e861f002d006e00880031666006c00880030182018c50d96a716c604e48d387c928ee1b9c58f82610d4a2d1406785811712216c26780df21f2186c3c087090fa20cdc26e853f16ed033e3c7959d1eae4e52031c01b234e030400d8003002207a43e48a1b163e1b8c13096a716c604e4067828723820c04a3b8062819f286c5b18139163e1b8c0f48a9b0b86069a060c01b0022000c06091a714362dfc58f8b630dc60492060c01b012f1dd4475401b8022000c00d8b3280b716ec26d87830b9e064200dc05b0022000c3b5863714362e2c36d80db00361f2c2488a9b026a0e243688b630b8609f44828b6f115e025c089850b2c821374201878716ed025e1e4920716a9006e00880031716286c5bf801b16c6159c095401b8022000c5bf80db17160abc36d8a1b00b61dac31b80cf01c6006c352964101821a1489781a2803700440018b7f055e2e2c36d89ad1352286c3b5912f16aa16f4257801b012e06bc5c486910c11038e0088003135a26a41c4832f07022a6c0f58b4513722e2206dc01100062e2c36d8a1b00b618dc13b8b1f04c20e1c06d8b63027214c45bf849102ca37640d78dbe81b7000c008805b01b612441148b6f09222a6c58f863717161b6c3b580e32c821e3c0d28b770722138c5a240e397160e1c36d80e30b8a16e45aa920b16ed036e0088003163e0e1c130805b019e139c008800317162dfc36d8a1b0ed618dc06d86a52c820304a0f8fc703472a6ca2785c716aa08e44ad40db97162dfc36d8a1b0ed63f1c5aa85bd2516045c46a81a90346182a067c01117aa033a02dc0db0aae00440018b3317161b6c0e68b6303aa15e450d81390f962dbc06e84db168a14241c08a9b004e170414385b516aa0c3c1858b771ea2016a0eacb8b0db6286c599855703d22c7c130857916de04e4013827d0b6a)))) (q (q (ReplayFast.packedGroup 6 0xb40048777002218dc8a98fb30f965a0c1d3839b073a0bec02280750412437c30a8827229e00a4373916f06f901d600483190c6e085c3a840458f96454c4fb8fb30b06052c07e40318296057a017c78f01a500b60048aab00123ecc14591530022000c3b58637005e3ef490981430086011401886a5153659045b1878f091a00b41338c4907222ddc6518ca5047a2d12016c78f1f7a484c03f8fb3025e0a2c8a983190eee1dac31b8279219e4d6401680d1270e56bc0b5808d077e241426c81f7115e1b3429a837314c901168a9863714be0c4457140438516054429c403180060024195802f03160d7c4338fb302863ef4008828b22a6010c3c780310c42099c624839100f2484c6518fbd00fe454c12f876b158e1d1ca5886fb010d00c63c78fbd242601fc8a9825f1f660a2c3bb863704f2433c9ac802d104e201c9c3816b071a0e6c0468ac71eee1d1c03f876b123e3d1c3c7812f0c6e19ac01881f701da14d441c966308b61eec81d87fd0dfe415c38085d513b6235a021c011001200bc7de8003242601fc7d9812f22a6097c14580450086002401780111f7a000caa0807480871dac021404580fe097c3b5863726b248b40468043958e24143a5861b115e32645d98506805f00247d9828b063200443bb80030c6e00bc02280430d4a590422f804f080656bc147860c809f3ecc22f878f2bee454c18c87770b260404416833e808b18dc52f8ae301560cfa021c009005e000c00895f70516454c18c87770086013c022809900f6010c00483190eee00bc7d98011000657dc31b804f008a026422f92dd0f22051c8a9828b219e4d64413880700724e1cb07839b2b2200c43888f9b08ae2b540dc910881331e440048fb3028e454c14583190eee0264133840f02110266004915304be0a2c00880030c6e433c4039387071a23d41c18b44809f3ecc0a395f705160c643bb807d18ae13bc47b8156808b3ecc097915304be0a2c18c87770ed618dc563891f0c321d1c3a5861b1e8e0114027807b84ce1832027c7910516454c86788070206583a022ca6d0d9a3262021c0091f6600bc0a395f700220a2c8a983190eee000c31b8593007e01ec022804f04ce0cfc04c878f008655f4050c683010d0266afb803f0b261b0c05d875b02ee025e3768455094e21ba027c0092bee004401f859322a6097c14580030c6e04049ac878f245a1b0c0278ecd07060d9c47a407babee3ecc145915300fa315c03d8267067e1be4103407b8516454c13c9359060901167d981472bee04bc8a9825f05161dac5638905123e1d1c3a5861b11723d1c3668c8f1932320482b85cf07e60e34397402f802200247d9828b0eee18dc0179641008a25e44e981210cd5011631b96410f1e1a947d9828b0632052c022957d051e0b941f940458c5e3ecc08c84030d4100be0048fb305160044001802f0c064ecc03d80450db62b8c5418ccf18962c2464d85d1110e330a03dc0091f660a2c0178603276625e409089d3063218dc3a880110eee000c03d866b031d01ee01f804f070a2bfc5018aeb00b62bba027c03f188e293461d805b187d011618c8fb308c601fc097915304be0a2c3bb95d7158e234430c874b043601fc01f86cd14c6323c5758561190100be00880091f660a2c8a980030296013c133811901ba01e4022802f289e2ab4a3040458db2011457140798022000c03aca9b070a2d12017c28b22a6099c1728fb30296097c18c8ac70c3200bc37683f31219018e50d8b7f153615845b7404f80123ecc0a5801122a6097c1458319000618dc867935914be48b404680cd005f575c5638f7711a2186c1e393832afa1e3c5408ccd160e158465a40098022000c4d780088037598c0e240098022000c599800900361c8400d80090f9600bc143830b06c6469c008800328ee1dac083811f0b1e24a439f8ae311f232943d6890510ca22bc0278b45153602bc5b1404f86662d8c1b98b54805f002400d872100360024a9480090f96006c0088637005e1a94b2082f10b1e088c025c527050d00be004801b005e05f408f402f803600b400880030c6e297ca99800903d209dc0c58929005e23e408b8ac71eee187430f804b014100be3e59477101e20bc25f81cf0be900b6295910c802f047c096880e80130044031801700121a9400d80110c6e00b41908547276648b41ca81df28ee076c1d187af0f92206cb20948d04221e3c0a6938706a6123434981b5159e0ee421a402d8022002400d8637005a00bc3e483a90fba0c4c19b86a509820102016c01b002e000c0088009005a469c5a28381009e1dac5bf8b6f1716068c5d287830b9e1b6c339404fa55606947d8402d80360024016801680831b9c14d873a805b000c008876b16fe2d145b78b1f0dc600b43e4805716c6068c5d281d2805b2dfc5b785cf0f062c7c5c580f503462e942ed845c802f005caa08017003600241ca854722a2000c0088395026218dcb208a5f01b600b200bc0090036004431b8017005e469c008801b0012005c31b802f0d4a033c5e9811e805f1a940fd9640802f00440018b7f00220024001801b002e469c5a283171536041c2df802f16c604ec020807b005a2dda020c6db0c8632dcb7e8174805f18dc35291a72c8218b4376876b04622ddc65181cb005e2b8c49291a3118a0a542ce843b0da900be2c580790a1e) (q (ReplayFast.packedGroup 6 0x28a044c01100fa048c026818b0026022404e92a7015e02c61c18b21018e2c9419080ce815f4a9c4878f4717262e444d889b317361dfca4285cf20ae4ee437f87011f223e3c0fe80d8813b0e1c19889d48113048c632407d802201a402680132bc6001c3d180af032e16bc24b89b716da046c5b54069809a000c5c18b7900d216ec09080f516b901a6001801116321b7c0268069024601ce0018013018501a6001801301ea02742d4404d8022000c3af8773009a107c3e492ac809b1f3400992a7121e3d1c48b87db0ef6044c06b80030ebe1b7c026934f20c6572c1ee806905ea1d4a034d4890bf24f3a026c0d70dbe1f3400992a7121e3d1c488811300061d7c3b48387009a1d4c3c793df03fe032a026d4b9164d01267ae87dd11460eda008c049009a1f2400880030e662e12024c01116fe012400880030b762e14b528b62809b00445bf801116660044024876f009a259c039807d031602ec48f8f470afe06043c8811f2c1a020c04081510a7a03cc034407d80222c7c1c3807316c601344b380b71436159c29881390916097c1e383f680e7004402496a5016d01a65c58b8928e22dda026c0110256004402480b700a62c7c1c3912f16c61dbc48f88e51e8e249445893df1716286c5c489ad0ace14c4a0e87890f021bf4930825f009a1d2c26f84e100d2592c352867880a70f649ef86f50ee61e440c0857f02de12ec332401b8fb2006a003c58b07ba1bd41f188a727be02248cb9071000d01260088003009202c403e805303de03d462b80c1199216ec039407d816201240088003170a123c060807d18ad02c602480b1017e010602080d38e6a1af43868c830d6618948cb870f075e03ac1478722819b1bbc35e87c90e7a1cec18687370e461c92020c7350dde1af43e4843f0c4e014498887230e4a0102060c6bd10fd019e37786bd2bf2019cadc8854817f004405bc003170902c602487c90022000c5c28b6f16fe1af424786ef00fa00fc7ac88ad024901fe2c9803f02ca04dc90e81b11b9101f6a4388952bf2465c3ad816280a7030403f404980a602c40088b7f0b7e16ec03980b700fa315c9ef83d9009102deaf180e280e7000c58180f51929014e0088b7f002202c403986d914be259c9ef83d90092189c1fb880919463f3c8cb8051000e02a40298b9d0dbe30b2029c96700a65bf405b40a9a32e1c140548f650da6441c8a184a12a7d02de66181970202312a029cca50db21b7c5e58bdd0a762f44a5c8931126a230446a8754800f162c45385110c7a055402994db0f9e0934369800720e611d2039c01100062e14039801127be02c405793ab17162dbc5998b1f174a2d542e78387094902be9ef86b70f1e0f743d1858b113627847c683290f621d942008759047641c421c8813284d01ce001801101622e1405b8b33015e01ca05bc3dd0cda1e8c0cb80bf016e30b460c8c2b183e2b0c5f886fd261902dea9a83dd0cda328c3b794b12076189c37483f70df60e34028897129b6093435840b1802204ac5bf80db034600440018b8502562dfc06d80b10f1e4f7c44d80d328d902c60018011170a0f745bf812b01b62dbc2de85b3171603345c48b3316aa2ddc05885df2972473c05b8b451262097c097885d0b0104ae5c586df163d036e09680db025504b606e80be82574eac49288b1024b2dbc50d8b33270a2d8a06dc0db00062e1403989e10f622dbc599876f0355036e05f8321245a0e541bd80b101b649ea039cb8b16de2e240398b32824331a43df88a10c71046e3b4958b11de148208bcb41022e1b7c37289d713ca278c6578cd10abe495c7e88f8f1f220bac38185ed2a05045e5a0876920c623bc4db8caf0a4232b2089cb2b06b6284a086c6270015040e408815a80e304dc0b280708203326c58493ad0cba3e8c98f40fd8236562c0ef80f881a713a406940ed80264a9c92880130f4e1bf49ee94930e51034e3ba944d2905001600180050ebd03465de85e1165253541ad8a10819f24dc59440c78fd6077c1ba40c395da21e4ac540bb817e0e1c2a38a2e815f0e1c0868bc281571afc912408d8b9e0232052c133027a0cb498a80c7120d02363029217279d01ce3b7947280c3194c2ef405184962432022c65f0cc2018410d4011a5821e2c3e08fbb0b221e7c35f803b036e1f1400887dd1f76155c3cf86a5000601445bc84070afa10b44ec8301147e17cc1d3838d07360c54082806d008a50a400486c700e6002436388ef2562491c46889d70c1626245288c5928462fea008c79f0d7e3eec00185890afa4ad41c6801080e717fc4eb4045848a29f428e8a7a805b01cc1054011965a2a545bc8b6926c22d72004c76d0ede301a001c0090022000c4d74015959e0d3a004c009068200b2004c02d00120c643bb8637008a023400a809929ea0cfa04ccfb302b2454c3c78319219e509c1a881870736240200ac08d008a00b4004831901323ecc8a9826d04ce103c00a833b15d102660468045005a002418c86370ea20c644b4408d808a1e3c01680090c6e023410b8100811b01143c7802d00120c6431b915305163ecc3e59683005e0a44147961d12c60a2419d8215073a0bec4e9878f05b21a3c3f88432810f1ddc18c876705160bf47d94045805a0024022807b8f220c648a987cb13ee15e401c835107360e6203cd59714ed01d613e8b62808b) (ReplayFast.packedGroup 6 0x22b428381d080b3329437d91c300b210ec0588ab11eb6321a058c4650e3631e2057c6f70cbe199c3ad8271058902a601380010dee001c03f802b013a026c051c39b0219022e8a081ba80930004013800700fe00ac055809d01360e3437b808d0e46062c1f083af02f657b43e780a3156e4e84b30939d057a0b0c53885eb143e11fc053808b002632945d28b5517161b7402440a79946090c132812327b9022e73c8da31d4e3ae47188eef01e20b6c04540a5820e2d545c58b7f16de1b740a240a38dee0274046817b2bda0e6c005409dab1a2adc026409b8dee02341a7817b006e0ebc1388064811b49ec14980d5061617f203fc007004e000437b83d9009a01fc1cd839d294e018c01b817b2bda199400582c3188901fe000802707b20134003806504e200dc0bd9775069d019602686f700c9018e13883e707ed001e0158027011200fc034800700c6004c20f8753254e1bf448b94850fb60b845a4406380d22dbc03f88ad11a2018a038c03f0b2617ac03880130189001e0008027011200ac01f859302ca0f64026808d026e001c30081c0811b004c20f87530dfa3f442e3814f0fe5022635f879e8057009cb52802a80fb1e441e588e1006d01d60c2803d09ea0a4a039cd391d663a6c77189091c5101ae1d383a9073a10f2015c0010056009c1ee804d00821ac2023ce2d1d4236740f98f030332011a026c6f70c5609a433240418ec20fa4172402b8002009c06e804112961bdc02681290dee0f748f284b125d2058440181832c92047424f802b01920394939834e80830004013894b0002009c37b8041009b0f748ea851109624ba44544041809a178402985eb004e0f742ab80010dee189c40483f707d210b4213826905ca01ac185804080d7202435283f70c4e01a437b877307460e341cd911f00160914161847d24ae2dbc5418a550c4501a60898b7e80cf1dec3c18b6e80a71fcc651404d80d6009a020c2bd0015009e01391a70001009e0138003009a3eb4020404d80061dd4a72807702ce1452020c11f00ed009e001802700261d7c5bc8b8303162da42af804100960484118805700f9012e5c18b69290a1bf45c0404180062de42e780130bc2065c49189b7290a157c38d8f90804f02dc00080031f76155c2c485910c7227f45ae80dd124609fc5b4884f004d00f63c881bc804b1ce42ac8c94803722b43c293f3185227a44f38c95176e16ec2ac84db0149005e13a8766802312bc046400fa80231cc65886c919a612bc2e78f92800f00fc0b28593026e070408a8627004900166648cb1160629fc66a8cd30ac2485ca5c4001800200140088001000a54a439089290b1e006c3e5804c800300040028003166a1d7a000c0050f96000414391c10fba51dc1cd80fb0c2a003c8658006801f17742f192e7020a03aa003c00500021f2c3ee91c1073651dc003800f01821cd405c400f800a1f2c00087dd23820e6c003803d050e03ec4ba8615147e0c54b9b85f5020a08444188957041a01b4ad385a5001d000600287cb000e000402080170b1e1adc06982f1009501265998a9b0a122d8a020c001000e0014020857927be100c35b8787009212fc18f87f510110126627828f0d6e100c3b994f7280a1e941d7404180021e3c003804119061acc8cb848f2b0a0eba020c001000a00f40f4800700925a8c2c180e7113641c40174001800e00040208ae1023d010600080052a5200143e580010082163c00d804d809a0a1c18a839b074d01362c780d50a4e1342020c005000e1314000c005008205c401e87cb2a4a15e40b28137163e185c0008a9b01362d52020c03d000a07a43e58007008201243778c3106261af426780df0e6e4ef41a2954d063501260958a1b16de01d454d4041800a1f2c8e0839b073a257201ec1f9000900462bd8491002d001e002800303f22e12002c0110026000c0038791008200142b285bb007a1f2402981810a8e0134203958b0db20122029c007008200142dd803d002215943c8801300061d7c3b9848f254e2444456874f1125001600280110006572c0268b5c808300440018b79009a044a01ec007000a004401e8041009b15fc02984bb00a9010600980d701d2107c36f92a72b160e1c058403d80062e0c5ae856500e5001600896a50009001e0088003009a001c01e804111222de42dd8b5c80830134003800300ce01045bc406780220134003803d02461f240c58013000601a4033807da54e246446a890f116a3d1c5ae89c718261deca4285cf2772136c82b96131f223e3c27286af05d603fc2f6901280d300440268007007a048c3e4818b0026000c02b806781a6033437d905f1fa5015e5ae8b69132e264c3bd94850b9e4ee492b8f911f1e04ec1758487287500f63e480570b16019c13b803d0de2131c1eb88a711061f6405a8c2f087211d43408740800f0134008806900fa2df40038089024603b45bd93df0fd90226af187a30bc1001e008807d16fa001c091801301122e5c60892a70dbe562c07e80f901de306a044c09d162e1b7cac54007802201f4034804d0ed2578c00387a30b5e065c5b38b3d16e2138c549407d80fa16f42dd85b300d2013400880890246029c5a380ed27be2d7a044c0112bc6034203ec01100fa048c034804d002602242d7877b0f36244448788ad1e8e0f649ef86d903120fdc40486df0152))) (q (ReplayFast.packedGroup 6 0x2341a7822b019216aa00ac5eb02e6204473c92571d4e07d41b48aca801f1be41e9400da2a60a2c18c877700061d4417b93590076058c916875d101600344758c6914d20022006c80b1f8e05e42ab9641000a4a9c48c88d5145600343d3811708910036b2085a880135904002892f2b15001e3ad816e8003001c00480010f960a1c1d3830b073a163c1cc400980020024003400b8d6e587c35e83bb2eda470a004c1f9000601dc37b81e2800f0004004800b000e003c0fd800c801f002c00381810f22000400486f70ee61adc2bf816f001e0134332958104e20162007c57f084a5832003c00b0002002437b8773000e5634266800d0c4a0112006d58d0dee0034333865f04e20082006c3e107a201d41d740078002002c0048773001a01341fb82710caa001c21183fb15c9001e003800b001a4e0c3c8800f007200f49c38fcb2991003e0008009001a1adc0268896801b002435b800100161bdc3b986530cb60f841e8842306da1bdc0b6803d075d002e00080090dee001c005800d0c4a4ae435b80150d350036003800b00120004006958d001e529c00f83af002b050409f400fab1a1bdc1d18737017a007a006c007001600040048773001a0204212804d001e0e54a538bb9002a0004004800d00160204212804d000e003ca538bb901060e6c1ce80eb0832022c3e78141006e11441e2401583660062007c04d0746019499b82c7002a0842006c00100121bdc3b9800d226a001c0058001001a0e54493838d001e469c00487a30ee6005c44481c308da0d2c1a1911f003609a432d8037031a0ef41e09591086256acaa484d70936470a00dc19300aa2e945bf8b630e162dba00bc001000e002c00689270736469c00486f70842105402683f70caa00ac00b401986960d0c105818d03d9005e1ca820d042205045da9590801b0004003800b234e00241d1830b001a22240e281c3029a05fc12b843d002e09a432d82bd058e49d401b922d041a536c1fc83c5089e07b200bc009000e07140a6888900021bdc03283d1075e0f2c01296bb1149003637b842100ca5854163834f036a0842005c00f0002002437b8773000e07bc034800b0f1e18949d492b90d6e252c9ef869b04d209c41e8821d099a164c01f8111002e06343b3800d071a014c2f58c4d024e2dbc7168d3b0f06419c90c400b8002003c00486f7000e002cac6801b0b2600fc00c839d294e009c826806d2b5211a2013c39d004e0e8433d4027804e564c0164027835a34f40098a1a8017000400486f7000e002c826842d084a01341fb827121ae0fc4345400b8002002437b8773000e006489a8001000e002400580190736469c37b868b004e0fdc015c2c30219009e000800700121bdc005868b015a02cc0078019071a164c01f806700d21dcc329865b07a2015416783cb16de315c93d86750b9e48641a58d13143500668d386f707460c2c00c80259036043200cc3a3041a5aec40f400b8002002437b8773000e01841ee8c6107d201341f880190082109c0a48037004a44d41cd91a7004e0b0c0054027841a043c168819b0969009637b83a32c2a0b1c1a795930419006e1ee85df0cbd003e0448009800e00243c880010006009c7d680770302151c2bf91a72c1a06fc493808302a214f407986c30b0e0e740758091011d002600780070002000c01392c1234e002403b8b5d16f216ec5b480250f06173c00d8b830056004c915845d0d9222b44778331176d00ae0018b6916ba16ec01585cf0dba12bc3119493120500ae5ae85bb00ee062c639805717f5006e8f08141025e1c142dd87830b9e485490e838d115622b41d388b511a21ebc39786050fca0902007c0070002000c013802b234e59045bc804b0036335422c800e803759040258cb119a633542e7801b13fd00ae00180090f161f043cf8fbb0f8a155c3fd85910d8e2de45b48b5d109e074c0d5805b1479009e00080030076017c03b401f8dee197c31480ae803b49eca538378800f00048d38001004e1bdc00e802b004e0074312800700021bdc3b993a9257209c41e88032803b001c00080270dee1dcc00e801f006a18ac134804d08460db200ec007004e000437b8047011a00f41d78791270e0fdc1388021006e53041fd84f100721dcc03c8ae508a217c42428555003a0e8a023c007004e011c0004059978e0aca023c3d927be013403180210ee618cc019c3cb043500863b987610c5201f2003c001004e1bdc0038021005709a49d440218056009c00386b509aa18943c780010dee1dcc35b93a92572133434d821d04e20f1c0c680712aa205ec0dd400d80260f2c01b818d002e014c7a440078056000401386f70ee6001c0558047006a00cc01083d10c5205a4476865f0cca00340458073057a0e8c1c6839506960d0c976818d23861bec053805927560292039c001004e1bdc0518001004e1bdc0238035006648b41e886290cca0084024c0790745003600080270dee011c1e886290cca197c0158169000e022c0bf800c808f00ac003802701561354000818b0dee01fc04e808d01361c8c1c68395009202bc35280a9052a0fdc13882bd058600dc0bd872d0f9e1de4045812f273a29c402380a700b3048c92b404787ee097c1578107008e024c1da836f1ee61602023cca5194617ac1fb825f2756011c2168427082a01cc02c952110ba) (q (ReplayFast.packedGroup 5 0x85c3e380970019002e0018001001200147de95f716ba454c18c8fb3028e058c3c5800f00261de4097800b002a16dc04286c68017000400291531f66017409780091f7a0c640a381630ef2004cafb878b001e1e6c48888ad00062d7498f875d001500563cd8911115a0052005c02902ae2dca004c001000a3ef48a983191f66051c0b1878b025e57dc001800b04de085c00493e5068d002e00280011f7a57dc8a983191f66051c0b1878b001e04bc02e87770006002c3e4885113ee1f749ac8357245a0e341cd83470582004614383130171003e2ab8491007d002e00080051f7a3ecc8a98319028e058c3ae875b0016104c135800f00161ba47de915306323ecc0a381630f1657dc3bb90df18ae0042007c147075e0652005cfbd22a60c647d9814702c61e2c09795f7000629fc00496410d8647043e5822f2d06008a002c0050dd200740008005001e005c012826b04de189c005801e804b00740078001002e0014135826f07a2195c0a9801f8036006200ec00f0002005c002827304d609bc37787350f9221441d38143073a0e547cc84b11741002e139814308da197c135826f00162ed40cb82ad00f20e6c1d1401b86320e5400e837a8033006461c82ac80232d545c58b8916de00445bf4019855a01440cf4017a2a60002007cfb30001001e5c2801316d22a545c28b5d0b864ee2002c0050682000400292132bd23ecc09780030242001c8d3964100122d0439c879b1222243c4568f470f8e22b40078015a51a2da2007cc8918fa52e4649400d90224f3c53540099992334c5db8cb119aa489c4554007800657a40908fb30286484c0979153051609e4b0e935904a21c8c916880b000e1f241d3863b071a134c1a3801316821ce483186d91591001e405829d2c82001c5a0873920c61b640d08a612b2e040a003ccc919a632c466a8a5f28e500160008fb3025e0a2c8a98319000600143e581f913ee0e9cb41822f07360e741ca83550f9e05ac17d8779000e1d444e982df04661e541f591a721f610ccb2085572c3e453c2d88b8516ba1e6c64e9286800f00048a980050f9627dc18c8fb3074e08bc1cd839d05f61f3c3bb8007072a0e340fc828b0006258c2c1814b0c1e472c133810b1f8e171c36c880b0b4240e45c2400580023ecc0979153000600341338095001200149cf838d16d22de490a8b5c800b590431c800516ba4ee45b44009800200348d380030002454c1458fb3001a03741338095063201bc04f800f18d2052c3ad96410d86005c0028811002a24bc92b8009071a1b640244015800a24bc00a40178632027c7d9915304ce01bc3ae80dd02ba04a4227806b0f62) (ReplayFast.packedGroup 4 0xc9d880008007000c4cc8001800e001400080090c4a0fd48a94009800a000402180090002001c07b800480130004003800506323ecc018840325820a2c8a98791000630d4b0e88070ea21d849fd838d01321a7c37d86a5142a2e142a18fd2800f0004003800522a60a2c135802107e9001e0038aab0001001e002879100020c643bb915305163ecc7d680430d8601ec1a68039007a0d541a893870736001c4bc810909de150429981ed001225ac3de40099f363fec21b40078f221ddc273824f0231001600080051f6600240a19153000e09ac00640078006000400292c11f6604bc00492131f7a001a004c00500020c647d9802f051e00240a3800b001b1adc1d788088017001400083191f6600bc1478009258203848a9961d042e02840274009800a000418c8fb3005e0a3c3c780090962021a004c0011f6604bc00292c10006001c0008319000a3ecc017828f0f1e18bc0434005801600240098001000a3ef48a983191f66051c0b1878b0ef204bc02e95f700061f2442887dd074e0e6c1ca8179234e2d7400780110d8e0052005c001000a3ef48a983191f66051c0b1875b001609bc135801b0dd20062005c009000200147de915306323ecc0a381630ef2004cafb878b001e1e6c4878f47122222b43ad812f00ba000c005833f04ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38271 : (runProg 6 (evenMask 217) (s38271,get4 s38271 0) p38271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h91 h94 h96 h100 h110 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38271 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z676,Z4748,Z676,Z676⟩,⟨(R u100 Z1797 100),Z5373,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2469,(R Z7197 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u100 Z182 100),Z3620,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z917,Z4896,Z917,Z917⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2645,(R Z7429 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z344 7),Z3830,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,⟨(R u63 Z2834 63),Z7811,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4146 u20 20) u84 84),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u62 Z1507 62),(R (R Z5178 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2278,(R Z6942 u80 80),Z2278,Z2278⟩,(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4773,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1858 100),Z5398,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2521 57),Z7278,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,Z3690,Z270,Z270⟩,⟨(R u117 Z1053 117),Z4926,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),Z5793,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2664,(R Z7483 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5074 u20 20) u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,(R Z6788 u80 80),Z2198,Z2198⟩,⟨Z2888,Z7831,Z2888,Z2888⟩⟩,⟨⟨Z557,(R (R Z4177 u20 20) u84 84),Z557,Z557⟩,⟨(R u96 Z1641 96),Z5225,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2332,Z7033,Z2332,Z2332⟩,(R Z3120 u92 92)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z783 u32 32),Z4796,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1895 u53 53),Z5561,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2572,(R Z7303 u80 80),Z2572,Z2572⟩⟩,⟨⟨(R u7 Z305 7),Z3735,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,Z4949,Z1106,Z1106⟩,⟨(R u100 Z2062 100),Z5825,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u100 Z2709 100),Z7668,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z467,(R (R Z3980 u20 20) u84 84),Z467,Z467⟩,⟨(R u91 Z1378 91),(R (R Z5110 u20 20) u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2230,Z6885,Z2230,Z2230⟩,Z2928⟩,⟨⟨(R Z596 u92 92),Z4280,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),Z5271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),(R Z7069 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4865,Z882,Z882⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨Z2608,Z7372,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z328 71),Z3782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5013,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6094,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z2789 62),Z7723,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z487,Z4055,Z487,Z487⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5154 u20 20) u84 84),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2249,Z6906,Z2249,Z2249⟩,(R u121 Z2961 121)⟩,⟨⟨Z638,Z4666,Z638,Z638⟩,⟨(R u100 Z1754 100),Z5329,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2431,Z7155,Z2431,Z2431⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z699 u80 80) u94 94),(R (R Z4754 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1846 100),Z5377,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2478 u64 64),(R Z7201 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z4907 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2649,(R Z7443 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),Z3837,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5054,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2160,Z6750,Z2160,Z2160⟩,⟨(R u117 Z2854 117),Z7818,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z541,(R (R Z4154 u20 20) u84 84),Z541,Z541⟩,⟨(R u62 Z1519 62),(R (R Z5185 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u100 Z2282 100),Z6957,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z4777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1862 100),Z5406,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2541 121),Z7284,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3696,Z288,Z288⟩,⟨(R u117 Z1062 117),Z4930,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,Z5799,Z2024,Z2024⟩,⟨Z2668,(R Z7487 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z6792 u80 80),Z2210,Z2210⟩,⟨(R Z2900 u64 64),Z7836,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4181 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5232,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7042,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4817,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5574,Z1902,Z1902⟩,⟨Z2581,Z7317,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z315 7),Z3754,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,Z4972,Z1115,Z1115⟩,⟨(R u100 Z2069 100),Z5841,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u117 Z2758 117),Z7678,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z473,Z4012,Z473,Z473⟩,⟨(R u91 Z1385 91),(R (R Z5139 u20 20) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2235,Z6889,Z2235,Z2235⟩,(R u57 Z2940 57)⟩,⟨⟨Z602,Z4382,Z602,Z602⟩,⟨Z1729,Z5282,Z1729,Z1729⟩,⟨Z2402,(R Z7078 u80 80),Z2402,Z2402⟩,(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4870,Z897,Z897⟩,⟨Z1945,Z5732,Z1945,Z1945⟩,⟨Z2613,Z7381,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3793,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6694,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7727,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z491,Z4082,Z491,Z491⟩,⟨Z1450,(R (R Z5159 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2258,Z6915,Z2258,Z2258⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z649,Z4687,Z649,Z649⟩,⟨Z1758,Z5333,Z1758,Z1758⟩,⟨Z2440,Z7165,Z2440,Z2440⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z4760 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1850 100),Z5383,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2502 u80 80) u110 110),Z7242,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z961 91),(R (R Z4913 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2656,(R Z7472 u80 80),Z2656,Z2656⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨(R u96 Z1223 96),(R (R Z5063 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2183 u110 110),Z6759,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u117 Z2863 117),Z7822,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4164 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 Z1569 63),Z5198,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u100 Z2288 100),Z6987,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),Z4785,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1866 100),Z5539,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2548 121),Z7290,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z1077,Z4938,Z1077,Z1077⟩,⟨Z2046,Z5805,Z2046,Z2046⟩,⟨(R (R Z2691 u20 20) u36 36),Z7609,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z446,Z3882,Z446,Z446⟩,⟨(R u28 Z1300 28),(R (R Z5085 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2217,Z6858,Z2217,Z2217⟩,⟨Z2914,Z7844,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z566 28),Z4189,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),Z5260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2347 u125 125),Z7054,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4853,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1909 117),Z5711,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2586,Z7340,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z319 71),Z3759,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z4977,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2074 100),Z5854,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7709,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z5143 u20 20) u84 84),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2239,Z6894,Z2239,Z2239⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨(R u100 Z1741 100),Z5290,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2408,Z7083,Z2408,Z2408⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4881,Z909,Z909⟩,⟨Z1957,Z5740,Z1957,Z1957⟩,⟨Z2620,Z7391,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),Z3821,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5029,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z6716 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2812 126),Z7780,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z514 u27 27),Z4102,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1470 u61 61),(R (R Z5165 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2269,Z6925,Z2269,Z2269⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z653,Z4737,Z653,Z653⟩,⟨(R Z1788 u36 36),Z5338,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2451 u127 127),Z7177,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R (R Z4765 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1854 100),Z5388,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2507,Z7266,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨(R Z1046 u53 53),(R (R Z4918 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2012 71),Z5781,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2660,(R Z7479 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z401 1),Z3863,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5067 u20 20) u84 84),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2188 u110 110),Z6763,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2879,Z7826,Z2879,Z2879⟩⟩,⟨⟨Z553,(R (R Z4168 u20 20) u84 84),Z553,Z553⟩,⟨(R u96 Z1582 96),Z5202,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2316 u61 61),Z7021,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z771,Z4791,Z771,Z771⟩,⟨(R u100 Z1870 100),Z5548,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2561,(R Z7296 u80 80),Z2561,Z2561⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨Z1101,Z4944,Z1101,Z1101⟩,⟨(R Z2055 u36 36),Z5817,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u100 Z2698 100),Z7630,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z456,Z3976,Z456,Z456⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5106 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,⟨Z2924,Z7849,Z2924,Z2924⟩⟩,⟨⟨Z587,Z4212,Z587,Z587⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2358 62),Z7064,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4860,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨Z2599,Z7348,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z324 71),Z3775,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5007,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z2772,Z7716,Z2772,Z2772⟩⟩,⟨⟨Z483,Z4038,Z483,Z483⟩,⟨(R u91 Z1393 91),(R (R Z5149 u20 20) u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2243,Z6898,Z2243,Z2243⟩,(R u121 Z2953 121)⟩,⟨⟨Z629,Z4595,Z629,Z629⟩,⟨(R u100 Z1750 100),Z5300,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2415 63),Z7091,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3328⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3609,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z913 u84 84),Z4887,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1974 u110 110),Z5750,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2635,Z7395,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z340 7),Z3826,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5036,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,Z6728,Z2131,Z2131⟩,⟨(R u126 Z2818 126),Z7798,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4126 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5172 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),(R Z6932 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3018⟩,⟨⟨Z657,Z4743,Z657,Z657⟩,⟨(R u100 Z1792 100),Z5366,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2456,Z7187,Z2456,Z2456⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z677,Z4749,Z677,Z677⟩,⟨(R u100 Z1799 100),Z5374,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2472,(R Z7198 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u100 Z185 100),Z3632,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z938 u20 20) u27 27),Z4901,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1984 7),Z5761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2646,(R Z7437 u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z361 71),Z3831,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5045,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2154,Z6743,Z2154,Z2154⟩,⟨(R u63 Z2842 63),Z7812,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4148 u20 20) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u62 Z1509 62),(R (R Z5180 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2279 100),(R Z6943 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),Z4774,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),Z5400,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2522 57),Z7279,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z271,Z3691,Z271,Z271⟩,⟨Z1054,Z4927,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z5794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2665,(R Z7484 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5077 u20 20) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2204,(R Z6789 u80 80),Z2204,Z2204⟩,⟨Z2890,Z7832,Z2890,Z2890⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4178 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5228,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2334,Z7034,Z2334,Z2334⟩,(R Z3121 u92 92)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4797,Z811,Z811⟩,⟨(R Z1897 u53 53),Z5567,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2573,(R Z7304 u80 80),Z2573,Z2573⟩⟩,⟨⟨(R u7 Z306 7),Z3737,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z4950,Z1108,Z1108⟩,⟨Z2064,Z5835,Z2064,Z2064⟩,⟨(R Z2714 u84 84),Z7669,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,⟨(R u91 Z1379 91),(R (R Z5112 u20 20) u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2232,(R Z6886 u80 80),Z2232,Z2232⟩,Z2929⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4284,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),(R Z7075 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨Z884,Z4866,Z884,Z884⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨Z2610,Z7376,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z329 71),Z3783,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5014,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6162,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2790 62),Z7724,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,⟨Z1447,(R (R Z5155 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2252,Z6909,Z2252,Z2252⟩,(R u121 Z2962 121)⟩,⟨⟨Z644,Z4681,Z644,Z644⟩,⟨Z1755,Z5330,Z1755,Z1755⟩,⟨Z2432,Z7156,Z2432,Z2432⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4757 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1847 100),Z5379,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2480 u64 64),Z7207,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z4910 u20 20) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),Z5769,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2651,(R Z7456 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z367 71),Z3840,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1210 96),(R (R Z5057 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2161,Z6755,Z2161,Z2161⟩,⟨(R u117 Z2855 117),Z7819,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z546,(R (R Z4156 u20 20) u84 84),Z546,Z546⟩,⟨(R u62 Z1520 62),(R (R Z5190 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2283 100),Z6975,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z745 71),Z4778,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1863 100),Z5410,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2542 121),Z7285,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨(R u117 Z1067 117),Z4931,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨Z2671,(R Z7488 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5081 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2212,Z6798,Z2212,Z2212⟩,⟨(R Z2904 u64 64),Z7838,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4182 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨(R (R Z2344 u110 110) u125 125),Z7048,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4819,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z5584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z7336,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z316 7),Z3756,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z4973,Z1118,Z1118⟩,⟨Z2070,Z5844,Z2070,Z2070⟩,⟨(R u117 Z2761 117),Z7680,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,⟨(R u91 Z1386 91),(R (R Z5140 u20 20) u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2236,Z6890,Z2236,Z2236⟩,(R u57 Z2945 57)⟩,⟨⟨Z609,Z4386,Z609,Z609⟩,⟨(R Z1735 u36 36),Z5283,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2404 63),(R Z7080 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3583,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z4873,Z899,Z899⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨Z2614,Z7382,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z333 71),Z3795,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5019,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7728,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,⟨Z1455,(R (R Z5160 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2261,Z6918,Z2261,Z2261⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z650,(R (R Z4733 u20 20) u84 84),Z650,Z650⟩,⟨Z1763,Z5334,Z1763,Z1763⟩,⟨(R Z2448 u127 127),Z7167,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,(R (R Z4761 u20 20) u84 84),Z705,Z705⟩,⟨(R u100 Z1851 100),Z5384,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2503 u80 80) u110 110),Z7245,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3661,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4914 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5776,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2657,(R Z7473 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R (R Z5064 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2185 u110 110),Z6760,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u117 Z2864 117),Z7823,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z550,(R (R Z4165 u20 20) u84 84),Z550,Z550⟩,⟨(R (R Z1574 u27 27) u32 32),Z5199,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2291,Z7016,Z2291,Z2291⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),Z4788,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1867 100),Z5540,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7292,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨Z1079,Z4941,Z1079,Z1079⟩,⟨Z2050,Z5808,Z2050,Z2050⟩,⟨Z2693,Z7624,Z2693,Z2693⟩⟩,⟨⟨Z450,Z3883,Z450,Z450⟩,⟨(R u28 Z1302 28),(R (R Z5086 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,Z6860,Z2219,Z2219⟩,⟨Z2917,Z7845,Z2917,Z2917⟩⟩,⟨⟨Z574,Z4191,Z574,Z574⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2351 62),Z7055,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4856,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),Z5712,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2589,Z7341,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z320 71),Z3760,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z5002,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2075 100),Z5855,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7713,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R Z5145 u20 20) u84 84),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2240,Z6895,Z2240,Z2240⟩,(R u121 Z2949 121)⟩,⟨⟨Z625,Z4582,Z625,Z625⟩,⟨Z1743,Z5292,Z1743,Z1743⟩,⟨(R u63 Z2409 63),Z7084,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z4883,Z910,Z910⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨Z2623,Z7392,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2813 126),Z7789,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,⟨(R Z1472 u61 61),(R (R Z5166 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u100 Z2270 100),Z6927,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z654,Z4740,Z654,Z654⟩,⟨(R Z1789 u36 36),Z5363,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2452 u127 127),Z7179,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R (R Z4766 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1855 100),Z5390,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2509 57),Z7267,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨(R Z1047 u53 53),(R (R Z4919 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2013 71),Z5786,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2661,(R Z7480 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5068 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6764 u80 80),Z2189,Z2189⟩,⟨Z2881,Z7827,Z2881,Z2881⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4170 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5205,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2318 u61 61),Z7029,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z773,Z4792,Z773,Z773⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨Z2563,(R Z7298 u80 80),Z2563,Z2563⟩⟩,⟨⟨Z297,Z3722,Z297,Z297⟩,⟨Z1102,Z4945,Z1102,Z1102⟩,⟨(R Z2056 u36 36),Z5818,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u100 Z2700 100),Z7636,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z459,(R (R Z3977 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5107 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,Z6878,Z2224,Z2224⟩,⟨Z2925,Z7850,Z2925,Z2925⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4260,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1698 65),Z5268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),Z7065,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4861,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5722,Z1925,Z1925⟩,⟨Z2602,Z7349,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z325 71),Z3776,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5009,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6029,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2783 62),Z7717,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,⟨(R u28 Z1410 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2245,Z6899,Z2245,Z2245⟩,(R u121 Z2955 121)⟩,⟨⟨Z631,Z4613,Z631,Z631⟩,⟨(R u100 Z1751 100),Z5301,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2423,Z7094,Z2423,Z2423⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3610,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z914 u84 84),Z4889,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1975 u110 110),Z5754,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2640,(R Z7403 u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z341 7),Z3827,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5037,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨Z2825,Z7800,Z2825,Z2825⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4128 u20 20) u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5173 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2275,(R Z6933 u80 80),Z2275,Z2275⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z663,Z4744,Z663,Z663⟩,⟨(R u100 Z1793 100),Z5367,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2459,(R Z7191 u80 80),Z2459,Z2459⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z678,(R (R Z4751 u20 20) u84 84),Z678,Z678⟩,⟨Z1817,Z5375,Z1817,Z1817⟩,⟨(R Z2475 u64 64),(R Z7199 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3633,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z940 u20 20),(R (R Z4904 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),Z5762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2647,(R Z7439 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z363 71),Z3833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z5048,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2157,Z6744,Z2157,Z2157⟩,⟨(R Z2848 u53 53),Z7814,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4150 u20 20) u84 84),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 Z1510 62),(R (R Z5181 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,(R Z6944 u80 80),Z2280,Z2280⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1860 100),Z5401,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2535 121),Z7281,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3692,Z286,Z286⟩,⟨(R u117 Z1056 117),Z4928,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),Z5796,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2666,(R Z7485 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5078 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z6790 u80 80),Z2207,Z2207⟩,⟨Z2897,Z7834,Z2897,Z2897⟩⟩,⟨⟨Z559,(R (R Z4179 u20 20) u84 84),Z559,Z559⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5229,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2336,(R Z7038 u80 80),Z2336,Z2336⟩,(R Z3123 u92 92)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4815,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z5569,Z1899,Z1899⟩,⟨Z2576,(R Z7305 u80 80),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,Z4968,Z1109,Z1109⟩,⟨(R u100 Z2067 100),Z5838,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u117 Z2746 117),Z7671,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z470,Z3994,Z470,Z470⟩,⟨(R u91 Z1381 91),(R (R Z5113 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,Z6887,Z2233,Z2233⟩,Z2930⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4288,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1706,Z5278,Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z7076 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z4868,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1936,Z5729,Z1936,Z1936⟩,⟨Z2611,Z7377,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5015,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z6394,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2792 62),Z7725,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,⟨Z1448,(R (R Z5157 u20 20) u84 84),Z1448,Z1448⟩,⟨Z2254,Z6911,Z2254,Z2254⟩,(R u121 Z2963 121)⟩,⟨⟨Z646,Z4683,Z646,Z646⟩,⟨Z1756,Z5331,Z1756,Z1756⟩,⟨Z2434,Z7158,Z2434,Z2434⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4758 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1848 100),Z5380,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2485,Z7212,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z954 91),(R (R Z4911 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2652,(R Z7468 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z370 71),Z3854,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1217 96),(R (R Z5059 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2162,Z6756,Z2162,Z2162⟩,⟨Z2857,Z7820,Z2857,Z2857⟩⟩,⟨⟨Z547,(R (R Z4160 u20 20) u84 84),Z547,Z547⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨(R u100 Z2285 100),Z6976,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z746 71),Z4781,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1864 100),Z5415,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7287,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨Z1070,Z4932,Z1070,Z1070⟩,⟨Z2038,Z5802,Z2038,Z2038⟩,⟨Z2677,Z7558,Z2677,Z2677⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u28 Z1291 28),(R (R Z5082 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,Z6803,Z2213,Z2213⟩,⟨Z2910,Z7839,Z2910,Z2910⟩⟩,⟨⟨Z564,(R (R Z4183 u20 20) u84 84),Z564,Z564⟩,⟨(R u1 Z1663 1),Z5258,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7050,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4824,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),Z5709,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2584,Z7338,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z317 7),Z3757,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z4974,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,Z5845,Z2072,Z2072⟩,⟨(R u117 Z2764 117),Z7683,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z477,Z4016,Z477,Z477⟩,⟨(R u91 Z1387 91),(R (R Z5141 u20 20) u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2237,Z6892,Z2237,Z2237⟩,(R u57 Z2946 57)⟩,⟨⟨Z615,Z4396,Z615,Z615⟩,⟨(R u100 Z1739 100),Z5285,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2406,(R Z7081 u80 80),Z2406,Z2406⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3585,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4874,Z907,Z907⟩,⟨Z1951,Z5735,Z1951,Z1951⟩,⟨Z2616,Z7383,Z2616,Z2616⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u71 Z1158 71),Z5022,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7729,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,⟨Z1461,(R (R Z5162 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2264 u36 36),Z6919,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z651,Z4734,Z651,Z651⟩,⟨Z1765,Z5335,Z1765,Z1765⟩,⟨Z2449,Z7168,Z2449,Z2449⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z4762 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1852 100),Z5385,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7246,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3663,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z4915 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2658,(R Z7474 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),(R (R Z5065 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2186,Z6761,Z2186,Z2186⟩,⟨(R Z2876 u127 127),Z7824,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z551,(R (R Z4166 u20 20) u84 84),Z551,Z551⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5200,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2295,Z7017,Z2295,Z2295⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z762,Z4789,Z762,Z762⟩,⟨(R u100 Z1868 100),Z5542,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7293 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨Z1082,Z4942,Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z5809,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2694,Z7627,Z2694,Z2694⟩⟩,⟨⟨Z452,Z3885,Z452,Z452⟩,⟨Z1313,(R (R Z5104 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2220,Z6866,Z2220,Z2220⟩,⟨Z2922,Z7846,Z2922,Z2922⟩⟩,⟨⟨Z576,Z4192,Z576,Z576⟩,⟨(R u65 Z1692 65),Z5262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2354 62),Z7061,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4857,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z5714,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2590,Z7342,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z321 71),Z3762,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5005,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨(R (R u117 Z2770 117) u125 125),Z7714,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z481,Z4024,Z481,Z481⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5146 u20 20) u84 84),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2241,Z6896,Z2241,Z2241⟩,(R u121 Z2951 121)⟩,⟨⟨Z626,Z4590,Z626,Z626⟩,⟨Z1746,Z5295,Z1746,Z1746⟩,⟨(R u63 Z2411 63),Z7087,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3325⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R Z911 u84 84),Z4884,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1971 u110 110),Z5744,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2632,Z7393,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5031,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2815 126),Z7792,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4122 u20 20) u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1485,(R (R Z5169 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2271,Z6928,Z2271,Z2271⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z655,Z4741,Z655,Z655⟩,⟨(R Z1790 u36 36),Z5364,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2453 u127 127),Z7183,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4768,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1856 100),Z5394,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2515 57),Z7274,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z268,Z3677,Z268,Z268⟩,⟨(R Z1049 u53 53),Z4921,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),Z5790,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2662,(R Z7481 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5070 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6784 u80 80),Z2194,Z2194⟩,⟨Z2884,Z7828,Z2884,Z2884⟩⟩,⟨⟨Z555,(R (R Z4171 u20 20) u84 84),Z555,Z555⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5206,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R Z2319 u61 61),Z7031,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3118⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z779 u32 32),Z4793,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1893,Z5552,Z1893,Z1893⟩,⟨Z2564,(R Z7300 u80 80),Z2564,Z2564⟩⟩,⟨⟨Z298,Z3732,Z298,Z298⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨(R u100 Z2057 100),Z5820,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u100 Z2704 100),Z7641,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z460,(R (R Z3978 u20 20) u84 84),Z460,Z460⟩,⟨(R Z1339 u94 94),(R (R Z5108 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,Z6879,Z2226,Z2226⟩,⟨Z2926,Z7851,Z2926,Z2926⟩⟩,⟨⟨(R Z594 u80 80),Z4276,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1700 65),Z5269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),Z7067,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,Z4862,Z859,Z859⟩,⟨Z1926,Z5723,Z1926,Z1926⟩,⟨Z2605,Z7351,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z326 71),Z3778,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5010,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2786 62),Z7719,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z485,(R (R Z4050 u20 20) u84 84),Z485,Z485⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R Z5151 u20 20) u84 84),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2246,Z6900,Z2246,Z2246⟩,(R u121 Z2956 121)⟩,⟨⟨Z632,Z4614,Z632,Z632⟩,⟨(R u100 Z1752 100),Z5305,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2428,Z7152,Z2428,Z2428⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3611,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z915,Z4891,Z915,Z915⟩,⟨(R Z1976 u110 110),Z5755,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2642,(R Z7406 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z342 7),Z3828,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5039,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,Z6732,Z2138,Z2138⟩,⟨(R u63 Z2830 63),Z7802,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z523,(R (R Z4134 u20 20) u84 84),Z523,Z523⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5175 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),(R Z6939 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z664,Z4745,Z664,Z664⟩,⟨(R u100 Z1794 100),Z5368,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2461,(R Z7193 u80 80),Z2461,Z2461⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z683,(R (R Z4752 u20 20) u84 84),Z683,Z683⟩,⟨(R u100 Z1845 100),Z5376,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2477 u64 64),(R Z7200 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z4905 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2648,(R Z7442 u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z364 71),Z3835,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u32 32),Z5049,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2159,(R Z6749 u80 80),Z2159,Z2159⟩,⟨(R u117 Z2852 117),Z7816,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4152 u20 20) u84 84),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u62 Z1518 62),(R (R Z5184 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2281,Z6956,Z2281,Z2281⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4776,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1861 100),Z5405,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7283,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z287,Z3694,Z287,Z287⟩,⟨(R u117 Z1058 117),Z4929,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),Z5797,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2667,(R Z7486 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5079 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R Z6791 u80 80),Z2209,Z2209⟩,⟨(R Z2899 u64 64),Z7835,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4180 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5230,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2339,Z7039,Z2339,Z2339⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4816,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),Z5570,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2579,(R Z7306 u80 80),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨(R u100 Z2068 100),Z5840,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2757 117),Z7672,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,⟨(R u91 Z1384 91),(R (R Z5138 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2234,Z6888,Z2234,Z2234⟩,(R u57 Z2939 57)⟩,⟨⟨Z599,Z4291,Z599,Z599⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨Z2401,(R Z7077 u80 80),Z2401,Z2401⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4869,Z895,Z895⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨Z2612,Z7379,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z331 71),Z3789,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z5016,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7726,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z490,Z4080,Z490,Z490⟩,⟨Z1449,(R (R Z5158 u20 20) u84 84),Z1449,Z1449⟩,⟨Z2255,Z6912,Z2255,Z2255⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z647,Z4685,Z647,Z647⟩,⟨Z1757,Z5332,Z1757,Z1757⟩,⟨Z2438,Z7163,Z2438,Z2438⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4759 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1849 100),Z5382,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2501 u110 110),Z7236,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z958 91),(R (R Z4912 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2655,(R Z7469 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R Z386 u80 80),Z3858,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u96 Z1222 96),(R (R Z5062 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2177,Z6757,Z2177,Z2177⟩,⟨Z2858,Z7821,Z2858,Z2858⟩⟩,⟨⟨Z548,(R (R Z4162 u20 20) u84 84),Z548,Z548⟩,⟨(R u63 Z1568 63),Z5197,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u100 Z2286 100),Z6985,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z748 71),Z4782,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1865 100),Z5533,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2547 121),Z7288,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z1076,Z4935,Z1076,Z1076⟩,⟨Z2044,Z5804,Z2044,Z2044⟩,⟨(R (R Z2689 u20 20) u36 36),Z7562,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨(R u28 Z1299 28),(R (R Z5083 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,⟨Z2911,Z7843,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4184 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1666 1),Z5259,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7051,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4851,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,Z5710,Z1908,Z1908⟩,⟨Z2585,Z7339,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z318 71),Z3758,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),Z4976,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2073 100),Z5850,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7684,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5142 u20 20) u84 84),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2238,Z6893,Z2238,Z2238⟩,(R u57 Z2947 57)⟩,⟨⟨Z620,Z4554,Z620,Z620⟩,⟨(R u100 Z1740 100),Z5289,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 Z2407 63),Z7082,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3586,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4876,Z908,Z908⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨Z2619,Z7390,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z335 7),Z3818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5027,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6715,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2809 126),Z7730,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,⟨(R Z1469 u61 61),(R (R Z5163 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2267 u36 36),Z6920,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z652,Z4735,Z652,Z652⟩,⟨(R Z1787 u36 36),Z5337,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2450 u127 127),(R Z7173 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R (R Z4763 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1853 100),Z5387,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2506 u80 80) u110 110),Z7263,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3665,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R (R Z4916 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5780,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2659,(R Z7478 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5066 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),Z6762,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2878,Z7825,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4167 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1581 96),Z5201,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2310,Z7020,Z2310,Z2310⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z765,Z4790,Z765,Z765⟩,⟨(R u100 Z1869 100),Z5544,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2560,(R Z7294 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z295,Z3718,Z295,Z295⟩,⟨Z1098,Z4943,Z1098,Z1098⟩,⟨(R Z2053 u36 36),Z5814,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u100 Z2695 100),Z7628,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z453,(R (R Z3903 u20 20) u84 84),Z453,Z453⟩,⟨Z1322,(R (R Z5105 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2222,Z6869,Z2222,Z2222⟩,⟨Z2923,Z7847,Z2923,Z2923⟩⟩,⟨⟨Z581,Z4200,Z581,Z581⟩,⟨(R u65 Z1694 65),Z5265,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2356 62),Z7063,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4859,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨Z2596,Z7346,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3763,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5006,Z1129,Z1129⟩,⟨Z2080,Z6014,Z2080,Z2080⟩,⟨(R (R u117 Z2771 117) u125 125),Z7715,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z482,Z4030,Z482,Z482⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5148 u20 20) u84 84),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,(R u121 Z2952 121)⟩,⟨⟨Z628,Z4594,Z628,Z628⟩,⟨(R u100 Z1749 100),Z5296,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2413 63),Z7088,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3326⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3606,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z912 u84 84),Z4886,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1972 u110 110),Z5745,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2634,Z7394,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5034,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6726,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2816 126),Z7793,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4124 u20 20) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1487,(R (R Z5170 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2272,Z6931,Z2272,Z2272⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z656,Z4742,Z656,Z656⟩,⟨Z1791,Z5365,Z1791,Z1791⟩,⟨Z2454,Z7186,Z2454,Z2454⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4770,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1857 100),Z5395,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2516 57),Z7276,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z269,Z3689,Z269,Z269⟩,⟨Z1051,Z4923,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5791,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2663,(R Z7482 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5071 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6785 u80 80),Z2196,Z2196⟩,⟨Z2885,Z7829,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4172 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u91 Z1591 91),Z5224,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2321 u61 61),Z7032,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R Z3119 u92 92)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,Z4794,Z780,Z780⟩,⟨(R Z1894 u53 53),Z5557,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2570,(R Z7302 u80 80),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),Z3733,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z4947,Z1105,Z1105⟩,⟨(R u100 Z2061 100),Z5821,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u100 Z2706 100),Z7660,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z461,(R (R Z3979 u20 20) u84 84),Z461,Z461⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2228,Z6884,Z2228,Z2228⟩,Z2927⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4278,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),(R Z7068 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4863,Z864,Z864⟩,⟨Z1927,Z5725,Z1927,Z1927⟩,⟨Z2607,Z7370,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z327 71),Z3780,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5012,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6086,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2787 62),Z7721,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z486,Z4053,Z486,Z486⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R Z5152 u20 20) u84 84),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨Z2248,(R Z6902 u80 80),Z2248,Z2248⟩,(R u121 Z2957 121)⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨(R u100 Z1753 100),Z5310,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2429,Z7153,Z2429,Z2429⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3613,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z916 u84 84),Z4892,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1977,Z5758,Z1977,Z1977⟩,⟨Z2643,(R Z7408 u80 80),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z343 7),Z3829,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z6733 u80 80),Z2145,Z2145⟩,⟨(R u63 Z2833 63),Z7804,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4136 u20 20) u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5176 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2277 100),(R Z6941 u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z675,Z4746,Z675,Z675⟩,⟨(R u100 Z1796 100),Z5370,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2463,(R Z7194 u80 80),Z2463,Z2463⟩,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38271 ok38271)
