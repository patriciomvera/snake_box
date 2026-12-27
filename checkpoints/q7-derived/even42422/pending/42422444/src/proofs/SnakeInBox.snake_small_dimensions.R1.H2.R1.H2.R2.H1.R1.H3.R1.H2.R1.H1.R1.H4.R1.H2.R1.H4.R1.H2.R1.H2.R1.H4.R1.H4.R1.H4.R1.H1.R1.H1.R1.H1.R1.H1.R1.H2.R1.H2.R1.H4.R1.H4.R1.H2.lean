import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s30184 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 900819985864507444) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 1117018059967332438) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108541542600) (lf 828753601236353050) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 221195) (lf 126452897726548) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 1117021358502264884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226456714) (lf 6493974564656153624584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835801273) (lf 1044953871946547238) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 837755298235498524) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 9150485882748046737466) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 6051198665889813790732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326241)) (node (node (lf 120407194820755) (lf 7084369473998944649260) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532061) (lf 1035937872303784008) (lf 1532061) (lf 1532061)) (node (lf 53332690018337) (lf 828750302298767380) (lf 53332690018337) (lf 53332690018337)) (lf 3211615))) (node (node (node (lf 1597573) (lf 864791193073483830) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 105558753935412) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 5903588682303826657288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 1044931881311010848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6346382602072256233604) (lf 1026943869403299936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 900819986804178998) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 8191237171017337569328) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645083369476) (lf 900805693018800156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 169328347742228) (lf 9150566947541339553850) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691900407449987498056) (lf 6493929530858903093260) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440941)) (node (node (lf 2214830093) (lf 7379562415175108132908) (lf 2214830093) (lf 2214830093)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 828759098391920660) (lf 15369789635) (lf 15369789635)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 918839886160166976) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 112155958018100) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477220814650114056) (lf 6493920521460625080328) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3014766) (lf 7231916400593078714404) (lf 3014766) (lf 3014766))) (node (node (lf 1302667) (lf 7084324429206577840156) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1035927976699134006) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 7231916385199915925512) (lf 13758963857) (lf 13758963857)) (node (lf 3178765) (lf 999917876880851032) (lf 3178765) (lf 3178765))) (node (node (lf 12416376981) (lf 1008892084881096732) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841239) (lf 8043699256020504772672) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7305658327697637818380) (lf 120410684874907) (lf 120410684874907)) (lf 3309887)) (node (node (lf 4228112411) (lf 9150485875051465343020) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 8486511192379956658252) (lf 106115691389105) (lf 106115691389105)) (node (lf 1044961022799544484) (lf 1044957169273520148) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 1035937874518523976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 126450683002932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 7969669054559328321544) (lf 14564270217) (lf 14564270217)) (node (lf 8121147479) (lf 8781442903887011250214) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 981870486713958428) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8634103147273783115830) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8191210127429340741640) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 14564139169) (lf 9150593952646429409308) (lf 14564139169) (lf 14564139169)) (node (lf 1531963) (lf 8412724209487914467392) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1044942875085275148) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 53328528777233) (lf 1053936877918928940) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 1035951066443415636) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7305703369191469744150) (lf 135805324288167) (lf 135805324288167)) (lf 85771235786780)))) (node (node (node (node (lf 548871) (lf 109960491499572) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 1053942375476805684) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 999900282681540634) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 119855827861590) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 8043618185729653817398) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996941) (lf 7305631303900850290696) (lf 5167996941) (lf 5167996941)) (node (lf 136904768684216) (lf 1044931881982099498) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150503897146556252218) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 828743704692031500) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 819749695953223724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565599924380) (lf 1008916274136924232) (lf 105565599924380) (lf 105565599924380)) (node (lf 15101321377) (lf 6125057704176870785044) (lf 15101321377) (lf 15101321377)) (lf 3375461))) (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 1204363) (lf 1204363)) (node (lf 3020201989) (lf 1026926274868150324) (lf 3020201989) (lf 3020201989)) (node (lf 127007083520195) (lf 6493884492663606050824) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960527) (lf 127555698163744) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 1117015861950873696) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8486403093894271664182) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 828753600028393480) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8191327243009885143088) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 8412616103305648078876) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9150593969139103825978) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 7231817308207136849932) (lf 16711950553) (lf 16711950553)) (lf 3391797)) (node (node (lf 10805813403) (lf 8265006130714777223212) (lf 10805813403) (lf 10805813403)) (node (lf 12819325103) (lf 1008918473160163404) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1044931880505704468) (lf 15504007331) (lf 15504007331)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 1008911878707740736) (lf 4630683653) (lf 4630683653)) (node (lf 3691307043) (lf 1035940071326974004) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 7969660047360073564168) (lf 119310502125765) (lf 119310502125765)) (node (lf 974899) (lf 891813892295540772) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 8043555121041219354652) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1008906378532274230) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 1044931879700398088) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3293453) (lf 8191237178713918963774) (lf 3293453) (lf 3293453))) (node (node (lf 14563942551) (lf 1116978477548601372) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322647) (lf 1008911876090396736) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 7969759128750899150860) (lf 120410617757850) (lf 120410617757850)) (lf 3440961)) (node (node (lf 6375858207) (lf 8412634126500250615852) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 119852807929940) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 6125057705276382412822) (lf 61029808365639) (lf 61029808365639)) (lf 3539321))) (node (node (node (lf 319495) (lf 112159514853452) (lf 319495) (lf 319495)) (node (lf 2617548809) (lf 1035947767908483124) (lf 2617548809) (lf 2617548809)) (node (lf 50033081294923) (lf 5903651732698609958920) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 1116978477548339228) (lf 1187981) (lf 1187981)) (node (lf 3288719405) (lf 7527136375461634375738) (lf 3288719405) (lf 3288719405)) (node (lf 5704933445) (lf 1044942874816839688) (lf 5704933445) (lf 5704933445)) (lf 3293463)) (node (node (lf 972878685320429716) (lf 9150638988642703196188) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1414162721943142426) (lf 8634112159970596012096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756454942) (lf 6124994653782087483412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 8486484153190006341676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1053967664244621396) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 8781442895090918227990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1116978478555529244)))) (node (node (node (node (lf 286739) (lf 9060401204) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 918836583665713204) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 8634103170363527299168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 6494001599448057430048) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 125353386082390) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 7527136373262611120182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 8781370829800298774536) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040845503) (lf 891813893100847152) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161240211) (lf 864776896133988380) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1026922976333430842) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 3457321)) (node (node (lf 1286173) (lf 8486322023603420708908) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 1117002666804428872) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 6494001592850987663380) (lf 6913040483) (lf 6913040483)) (lf 3539301))) (node (node (node (lf 1597587) (lf 900822189115768890) (lf 1597587) (lf 1597587)) (node (lf 6778298373) (lf 918844280247222324) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177416278150) (lf 7969624018563054534664) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 6494001601647080685604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 1117018060974129252) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 8043699250522946633782) (lf 11879686309) (lf 11879686309)) (node (lf 16040714443) (lf 7453232278088559411208) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 127556101013566) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965446) (lf 918820091662532636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512780695877238806) (lf 900825484362317888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 828750301761896460) (lf 6107586635) (lf 6107586635)) (lf 3359031)) (node (node (lf 10537312397) (lf 9150449846254446313516) (lf 10537312397) (lf 10537312397)) (node (lf 7084410014100092207262) (lf 1117004865827668044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848542276) (lf 1044939577087213588) (lf 195719848542276) (lf 195719848542276)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 109956800512007) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 123151745450036) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012103) (lf 5903633718300100444168) (lf 15638012103) (lf 15638012103)) (node (lf 2023635) (lf 7969885242734605287460) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 8633850931400998748188) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8412697182392592056374) (lf 11879702699) (lf 11879702699)) (node (lf 123158994157712) (lf 891813890416492552) (lf 123158994157712) (lf 123158994157712)) (node (lf 3244303) (lf 1044953874094030918) (lf 3244303) (lf 3244303))) (node (node (lf 10805747849) (lf 1116978477548617756) (lf 10805747849) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 1116998268757901376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745501) (lf 7969786150348663422988) (lf 745501) (lf 745501)) (lf 3178821)) (node (node (lf 14966595743) (lf 1008900880974118956) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 128649974693972) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 6494001593950499291158) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1035940071326973963) (lf 1368199) (lf 1368199)) (node (lf 162730942447624) (lf 1035951066443415604) (lf 162730942447624) (lf 162730942447624)) (node (lf 99740291233317385788735498) (lf 7305604282303086018568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023655) (lf 1071957877524906022) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 819740899725983772) (lf 11879587985) (lf 11879587985)) (node (lf 401453) (lf 8486367067296275890234) (lf 401453) (lf 401453)) (node (lf 48933972254741) (lf 7969903241739952013320) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 1269787) (lf 918828887084269612) (lf 1269787) (lf 1269787)) (node (lf 12550824107) (lf 918844280918343752) (lf 12550824107) (lf 12550824107)) (node (lf 15101321435) (lf 6051225691885624573972) (lf 15101321435) (lf 15101321435)) (lf 3359063)) (node (node (lf 15100813471) (lf 8486511174787770613804) (lf 15100813471) (lf 15100813471)) (node (lf 55530505183301) (lf 1008926169741606998) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 127555698081814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 128651921014836) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1026922976333217844) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 9150639029324633423974) (lf 47833655337027) (lf 47833655337027)) (node (lf 129207851638955) (lf 1044926383752790048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136196747268) (lf 136348502523990) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 8265006136212335362102) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (node (lf 15973728446) (lf 1071957878195994672) (lf 15973728446) (lf 15973728446))) (node (node (lf 46732801122323) (lf 8486367050803601473564) (lf 46732801122323) (lf 46732801122323)) (node (lf 837769598262853778) (lf 981886979388653626) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 8781316788803793485836) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 15944730714125) (lf 8043618180232095678508) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 9150566955237920948296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459523) (lf 7969741118750436147220) (lf 7181459523) (lf 7181459523)) (lf 3457383))) (node (node (node (lf 872488965) (lf 1008908580172857402) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1008916274136809524) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 5534689829625983565832) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 1044926384021225508) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 100061330178102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214409) (lf 828755799051681800) (lf 13893214409) (lf 13893214409)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488019) (lf 8486421093999130017820) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8486403099391829803072) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 6493992581253686394892) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 2214846487) (lf 8043681230626878980140) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 8486484170782192386124) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 8191246162823429537812) (lf 125909316706469) (lf 125909316706469)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 1008916276754251848) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 136347495596084) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 828744803935240200) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 7231916401692590342182) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 900805692213329948) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 127555697967112) (lf 6107619411) (lf 6107619411)) (lf 3178773)) (node (node (lf 14563844233) (lf 9150566931048665137180) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184567) (lf 8265123235300205346880) (lf 136902151184567) (lf 136902151184567)) (node (lf 696397) (lf 999900281742016524) (lf 696397) (lf 696397)) (lf 3162439)) (node (node (lf 12819095703) (lf 1116987273641623596) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1035947767908483156) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 8191102048734865047574) (lf 135805726957799) (lf 135805726957799)) (lf 126452897726475))) (node (node (node (lf 9740205138888510980100) (lf 119856096297044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58826892337187) (lf 1053967664244621364) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 8781343808202534502408) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307161176) (lf 1044942876830105638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 8486322014807327686684) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 8043681238323460374586) (lf 4362477585) (lf 4362477585)) (node (lf 52232775720983) (lf 1044957168468213768) (lf 52232775720983) (lf 52232775720983)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 1008900880973856812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 109956934828104) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 7305604288900155785236) (lf 14967070927) (lf 14967070927)) (lf 3277145)) (node (node (lf 15100813457) (lf 9150611975841031946284) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 1117012562409111638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 828750302701420570) (lf 136904835915977) (lf 136904835915977)) (lf 981879285827190828))))) (node (node (node (node (node (lf 155653) (lf 100064618266676) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 100061195714612) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1117021358502264918) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093896) (lf 7305658335394219212826) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 352267) (lf 126450682986507) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7084387493895012302902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 828750301493461000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905708339416) (lf 8781623047872106397734) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10403094675) (lf 8043618171436002656284) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 918836584202731578) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 6124985642184786214924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 120409073901723) (lf 7379517379178834346028) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581229) (lf 1053952271081701448) (lf 1581229) (lf 1581229)) (node (lf 6510288929) (lf 7231844334202947633172) (lf 6510288929) (lf 6510288929)) (lf 3277151))) (node (node (node (lf 1204359) (lf 900819990092513334) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 105558888153140) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 6051162634893771505672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071985919098699946) (lf 882806692772347936) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 1035951068658057312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 8043681236124437119030) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1044925282630533128) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7969885249331675054128) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 900805693153017884) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 8412724206189379584058) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987481672) (lf 6051225687487578062860) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3457325)) (node (node (lf 1946329101) (lf 864785692092792876) (lf 1946329101) (lf 1946329101)) (node (lf 12953575583) (lf 9150639012831959007304) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 7231916391796985692180) (lf 15369789603) (lf 15369789603)) (lf 3539307))) (node (node (node (lf 2483134469) (lf 105562176651328) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 981896874993221684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665352) (lf 828743704423596040) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 24696963120) (lf 7305703376888051138596) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433739) (lf 7379472334386467536924) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1053942375477051446) (lf 7449485359) (lf 7449485359)) (node (lf 15101173905) (lf 7305703361494888349704) (lf 15101173905) (lf 15101173905)) (node (lf 3195149) (lf 127557845844056) (lf 3195149) (lf 3195149))) (node (node (lf 14563860629) (lf 1026906483659014172) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 8265060184905422045248) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 7453232280287582666764) (lf 122060489244874) (lf 122060489244874)) (lf 3350935)) (node (node (lf 6375596059) (lf 918828887621337132) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 8634085144969901506636) (lf 12953526449) (lf 12953526449)) (node (lf 125909249589412) (lf 6125039690877872898070) (lf 125909249589412) (lf 125909249589412)) (lf 3424633))) (node (node (node (lf 1105927) (lf 1117002667811340360) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 128649974693940) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012041) (lf 8191029983444245594120) (lf 15638012041) (lf 15638012041)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1008892084880834588) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9150620988537844842550) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 7305793433487435923464) (lf 14698569875) (lf 14698569875)) (lf 3211543)) (node (node (lf 14564139145) (lf 8486529180390187106332) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 8486511185782886891584) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1044943974596919308) (lf 53332690034775) (lf 53332690034775)) (lf 3457353)) (node (node (lf 53330676293661) (lf 1116987273641639980) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1053965465221333076) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969786155846221561878) (lf 128108608413863) (lf 128108608413863)) (lf 85770967367708)))) (node (node (node (node (lf 155659) (lf 112159246352436) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1116992771199516724) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878649893058) (lf 9150621008329054142554) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630363545429098570) (lf 127555698114586) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1400971) (lf 119856096297046) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 8264979114614571089974) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167947789) (lf 7453205256490795139080) (lf 5167947789) (lf 5167947789)) (node (lf 16577847519) (lf 855785095679164458) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 102260353433658) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 7010429357724455305228) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 8043618172539944263818) (lf 8043600165833586163756) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1026930672914841672) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 6272631656766815633428) (lf 15101272225) (lf 15101272225)) (lf 3391845))) (node (node (node (lf 1335435) (lf 1026920779659116598) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 1035933474257109044) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 828739306377019400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449927759) (lf 1044942876427452448) (lf 7449927759) (lf 7449927759))) (node (node (lf 385041) (lf 1117015862219309152) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 8633977046484216512566) (lf 11611234469) (lf 11611234469)) (node (lf 1958095) (lf 7010510420318724866056) (lf 1958095) (lf 1958095)) (node (lf 3318163) (lf 1044953872617635888) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 8486403079600620503068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 9150620990736868098106) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 7305604284502109274124) (lf 16711885001) (lf 16711885001)) (lf 3424565)) (node (node (lf 10537361557) (lf 8412580083304722071596) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 1026932871938080844) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 891813891221798932) (lf 15772442819) (lf 15772442819)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1035933476472012864) (lf 4630814725) (lf 4630814725)) (node (lf 6912532515) (lf 1117004865827602484) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147973) (lf 8191020976244990836744) (lf 128106595147973) (lf 128106595147973)) (node (lf 811059) (lf 972878685588357156) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 8264916049926136627228) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1053942375477067830) (lf 4228243495) (lf 4228243495)) (node (lf 113263389507728) (lf 8781442887394336833544) (lf 113263389507728) (lf 113263389507728)) (node (lf 3326221) (lf 1044943978355015748) (lf 3326221) (lf 3326221))) (node (node (lf 12416376969) (lf 981870486714236956) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 1026926274868314176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794715) (lf 828759097855049740) (lf 794715) (lf 794715)) (lf 3473729)) (node (node (lf 10805829787) (lf 9150503889449974857772) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 123151745466452) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6272631657866327261206) (lf 61029808136231) (lf 61029808136231)) (lf 3187075))) (node (node (node (lf 581639) (lf 981896878281670732) (lf 581639) (lf 581639)) (node (lf 3288653833) (lf 1053962166686400564) (lf 3288653833) (lf 3288653833)) (node (lf 58829174317131) (lf 6493947543058389352456) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040055) (lf 972878685722574886) (lf 2040055) (lf 2040055))) (node (node (lf 10805715081) (lf 7084369465202851627036) (lf 10805715081) (lf 10805715081)) (node (lf 3288719405) (lf 864793388674187322) (lf 3288719405) (lf 3288719405)) (node (lf 5704933397) (lf 7969885227341442498568) (lf 5704933397) (lf 5704933397)) (lf 3326231)) (node (node (lf 972878684649324680) (lf 819749693805723692) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819325107) (lf 9150620994035402981440) (lf 12819325107) (lf 12819325107)) (node (lf 12913153249393488019486) (lf 6493929535256949604372) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260747)) (node (node (lf 10625756967207516225552) (lf 8634058105779951190060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1117018059967332436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 882806692101259286) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1116978478823964700)))) (node (node (node (node (lf 548883) (lf 9328836660) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 102260219002932) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 9150612004428334268512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 126452897726550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 864791189650931766) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758931085) (lf 6125057697579801018376) (lf 13758931085) (lf 13758931085)) (node (lf 16510730462) (lf 972878686393663536) (lf 16510730462) (lf 16510730462))) (node (node (lf 7748434236364146507923) (lf 8043645193033766928412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1035930175722389562) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (lf 3162411)) (node (node (lf 18143888236565) (lf 8633895976193365557292) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 8265123239698251857992) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181475939) (lf 828753600833699860) (lf 7181475939) (lf 7181475939)) (lf 3359079))) (node (node (node (lf 1597603) (lf 900822189384204346) (lf 1597603) (lf 1597603)) (node (lf 29140078338053) (lf 109956800512052) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177349128326) (lf 8190984947447971807240) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943847) (lf 828753601907441700) (lf 16040943847) (lf 16040943847))) (node (node (lf 647215) (lf 1117018061242564708) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8265060179407863906358) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7969741112153366380552) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 999906881764573252) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 8043699236229295472668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 8043681241621995257920) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586587) (lf 7231844329804901122060) (lf 6107586587) (lf 6107586587)) (lf 3522871)) (node (node (lf 720662262378037388) (lf 7527172396562072010796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 981896874993303628) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 8191237155624174780436) (lf 195719848542244) (lf 195719848542244)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 109960223162440) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 125351037141044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 6051207670890045292552) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 1044943976207532068) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 819740897712701468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8486484158687564480566) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 909828288926007304) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 1044957172628963398) (lf 3260687) (lf 3260687))) (node (node (lf 12416458901) (lf 8265123215508996046876) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 981890277923536960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794709) (lf 8191147079233580695564) (lf 794709) (lf 794709)) (lf 3195205)) (node (node (lf 10671579287) (lf 1026915279752036396) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 136347495612500) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 828753600967917590) (lf 131407277777123) (lf 131407277777123)) (lf 85771235328007))) (node (node (node (lf 1630343) (lf 1117004866834595916) (lf 1630343) (lf 1630343)) (node (lf 162730942431240) (lf 1053965465221333044) (lf 162730942431240) (lf 162730942431240)) (node (lf 120410416455883) (lf 7453178234893030866952) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023607) (lf 7305793449980110340134) (lf 2023607) (lf 2023607))) (node (node (lf 1319057) (lf 819740899860201500) (lf 1319057) (lf 1319057)) (node (lf 4362477613) (lf 7527172404258653405242) (lf 4362477613) (lf 4362477613)) (node (lf 5704818709) (lf 8191327221019652587528) (lf 5704818709) (lf 5704818709)) (lf 3277083)) (node (node (lf 50031738724379) (lf 94563637559340) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 8265060189303468556360) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195679) (lf 6125012668180596998164) (lf 123710025195679) (lf 123710025195679)) (lf 3539287)) (node (node (lf 12953329821) (lf 8634085127377715462188) (lf 12953329821) (lf 12953329821)) (node (lf 55531042054213) (lf 1026940568519524438) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567060373548)))) (node (node (node (node (lf 1138821) (lf 128652189450292) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1116994970222805044) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 5460866824533992112136) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857656139978) (lf 828759099197227040) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552868493) (lf 136348770959446) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 8486367065097252634678) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7231862342004387381256) (lf 6375989323) (lf 6375989323)) (node (lf 135255903944894) (lf 1044939578966261808) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 46732801187861) (lf 8633941003393546321948) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1008908577555529786) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 6051207673089068548108) (lf 66526963769417) (lf 66526963769417)) (lf 3309867)) (node (node (lf 1946378261) (lf 8264979109117012951084) (lf 1946378261) (lf 1946378261)) (node (lf 11732412989545260630046) (lf 8412724213885960978504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459491) (lf 8191102047635353419796) (lf 7181459491) (lf 7181459491)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 1035930175722176523) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 1053952271081603124) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 5682263782215928414216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 7969759141945038684196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 1117021359509012586) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 981884780365381686) (lf 1433647) (lf 1433647)) (node (lf 15101190349) (lf 7453250292487068925960) (lf 15101190349) (lf 15101190349)) (node (lf 3227913) (lf 127556637884486) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 9150503880653881835548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 8633977051981774651456) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7969732107153134878732) (lf 122610245066955) (lf 122610245066955)) (lf 3473723)) (node (node (lf 4228128799) (lf 8265042159511796252716) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 8634058123372137234508) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474179749) (lf 1044943975133790228) (lf 128108474179749) (lf 128108474179749)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 1026930675263766600) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 119852807929908) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 7231799291609604079624) (lf 128107668906181) (lf 128107668906181)) (node (lf 135255098540210) (lf 7305703377987562766374) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 918820090991247388) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8486511180285328752694) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 7231979435594699227144) (lf 5839151171) (lf 5839151171)) (lf 3195157)) (node (node (lf 14564139157) (lf 8412724189696705167388) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 8412697187890150195264) (lf 16711622839) (lf 16711622839)) (node (lf 696349) (lf 127555697999884) (lf 696349) (lf 696349)) (lf 3211591)) (node (node (lf 14966579351) (lf 981879282807259180) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1053962166686400596) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 6494019608349008805910) (lf 131407277777095) (lf 131407277777095)) (lf 900805696441352220))) (node (node (node (lf 900799099506311300) (lf 123154362794068) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 1117018059967332404) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 6051252706886319079432) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924214) (lf 7969885243834116915238) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 8633895967397272535068) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 8265042167208377647162) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 3211553)) (node (node (lf 120407194837147) (lf 1026915279751774252) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 981894675970031688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 1044919785877618708) (lf 14967070879) (lf 14967070879)) (lf 3293529)) (node (node (lf 15101075617) (lf 8634112148975479734316) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 1026943867054456918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 7231844337501482516506) (lf 136904835899593) (lf 136904835899593)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 548869) (lf 102263909990452) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 981884780365135924) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 8412724223781565628506) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080077512) (lf 828759098794573850) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 614411) (lf 136348502523988) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 7379535399074901999670) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 7010483398720960593928) (lf 1679437) (lf 1679437)) (node (lf 136905708339384) (lf 1044957170481479718) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013707411) (lf 8264979100320919928860) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 8043699252721969889338) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511405016791359471638) (lf 6272559594774731063308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211559)) (node (node (lf 120409073868947) (lf 7527091331768779194412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581213) (lf 1117002666804412488) (lf 1581213) (lf 1581213)) (node (lf 15101321433) (lf 7305631310497920057364) (lf 15101321433) (lf 15101321433)) (lf 3318163))) (node (node (node (lf 1335431) (lf 100064618512438) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 981890277923356724) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 6124949611188743929864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 891813892027105312) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 1035951066443415563) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 8265042165009354391606) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695947) (lf 6272640657369000624136) (lf 1695947) (lf 1695947)) (node (lf 3260675) (lf 1044943977012838448) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 8043681221830785957916) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680279) (lf 8486511182484352008250) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 6125012663782550487052) (lf 136904298930377) (lf 136904298930377)) (lf 3522861)) (node (node (lf 88521223397525) (lf 864785692227010604) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 112155958083660) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 7305703368091958116372) (lf 15772475619) (lf 15772475619)) (lf 3260783))) (node (node (node (lf 4630618117) (lf 105562445086784) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 1008918473160097844) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477229061188648968) (lf 7010429355525432049672) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3014704) (lf 7969786163542802956324) (lf 3014704) (lf 3014704))) (node (node (lf 1695883) (lf 7527046286976412385308) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1116992771199762486) (lf 3154468903) (lf 3154468903)) (node (lf 15101141137) (lf 7453277314084833198088) (lf 15101141137) (lf 15101141137)) (node (lf 3244301) (lf 127558248497246) (lf 3244301) (lf 3244301))) (node (node (lf 10805764233) (lf 1035913683047972892) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 105558888316992) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 8191102043237306908684) (lf 122060489244826) (lf 122060489244826)) (lf 3375425)) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 12953526433) (lf 9150593979034708475980) (lf 12953526433) (lf 12953526433)) (node (lf 127558718357668) (lf 6493974572352735019030) (lf 127558718357668) (lf 127558718357668)) (lf 3449251))) (node (node (node (lf 73735) (lf 1117002668079775816) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1008926169741606964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 1044917586049024008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798679) (lf 882806693175001126) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1026906483658752028) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9150639002936354357302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119860928987282) (lf 7453367386077380771848) (lf 119860928987282) (lf 119860928987282)) (lf 3227927)) (node (node (lf 828750302433935496) (lf 9150611967044938924060) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414164371814629418) (lf 8634085138372831739968) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 1044953870201716748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 53330676293649) (lf 8265123224305089069100) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1117015860944044116) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8191147084731138834454) (lf 131407143526599) (lf 131407143526599)) (lf 981870490002604060)))) (node (node (node (node (lf 286731) (lf 9060384820) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 864793387331960884) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 9150639022727563657306) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630363545429098538) (lf 6125057710773940551712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1663115) (lf 123154362794070) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 8412553067204515938358) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 8191075019440519381000) (lf 13758980293) (lf 13758980293)) (node (lf 16577847487) (lf 127555698245674) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161207443) (lf 7527136358968959959068) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 981886979388637242) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (lf 3408169)) (node (node (lf 8043618171440365453450) (lf 8264961094718503436332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1035937872303800392) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 6493992585651732906004) (lf 123709958062240) (lf 123709958062240)) (lf 3424613))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 1597579) (lf 1597579)) (node (lf 3557072901) (lf 1053947873035026484) (lf 3557072901) (lf 3557072901)) (node (lf 8486430125394151096454) (lf 7305541231908302716936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 1044943975939096608) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 1035953267681312868) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7231871349203642138632) (lf 13893198023) (lf 13893198023)) (node (lf 3326211) (lf 8781623053369664536624) (lf 3326211) (lf 3326211))) (node (node (lf 10256777031044682629126) (lf 9150485866255372320796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 9150639005135377612858) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007624) (lf 6051252709085342334988) (lf 136354476007624) (lf 136354476007624)) (lf 3473717)) (node (node (lf 10537361549) (lf 8486367059599694495788) (lf 10537361549) (lf 10537361549)) (node (lf 12819292335) (lf 1035940071327039564) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 127555698065428) (lf 15772442787) (lf 15772442787)) (lf 3408241))) (node (node (node (lf 9463472261) (lf 1116998269764829248) (lf 9463472261) (lf 9463472261)) (node (lf 3691372583) (lf 5772050484) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 1044916486537379848) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 127555698196516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 8412490002516081475612) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1116992771199778870) (lf 7449468967) (lf 7449468967)) (node (lf 123159128408208) (lf 855785093397463048) (lf 123159128408208) (lf 123159128408208)) (node (lf 3162383) (lf 1044953873959813188) (lf 3162383) (lf 3162383))) (node (node (lf 14563860617) (lf 1008892084881113116) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925158) (lf 1035933474257272896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745557) (lf 7231916387398939181068) (lf 745557) (lf 745557)) (lf 3522881)) (node (node (lf 10805829783) (lf 94563772039212) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 125351037157460) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 6493992586751244533782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847))) (node (node (node (lf 1122439) (lf 1026932874287022156) (lf 1122439) (lf 1122439)) (node (lf 3288637449) (lf 1117012562409111604) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 828747002958528520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 7379517370382741323804) (lf 11879456905) (lf 11879456905)) (node (lf 4362477615) (lf 8043645209526441345082) (lf 4362477615) (lf 4362477615)) (node (lf 5973385285) (lf 8191246156226359771144) (lf 5973385285) (lf 5973385285)) (lf 3162395)) (node (node (lf 972878685320429704) (lf 837764092583641132) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819325099) (lf 9150639008433912496192) (lf 12819325099) (lf 12819325099)) (node (lf 12913148743045081579550) (lf 7231799298206673846292) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342667)) (node (node (lf 10625756967207516209168) (lf 9150566939844758159404) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 1117019159478976596) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 891813891356016662) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 864785695515344940)))) (node (node (node (node (lf 548899) (lf 123154362794036) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 981886979388424244) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 9150621011627589025888) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407411962027) (lf 7231871362397781671968) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 126450683002891) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 864791189785149494) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713499443340) (lf 6272631650169745866760) (lf 112713499443340) (lf 112713499443340)) (node (lf 16510730430) (lf 999900284157935664) (lf 16510730430) (lf 16510730430))) (node (node (lf 1220629) (lf 8265006121918684200988) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1053944574500307002) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 8191020978444014092300) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 18143888236557) (lf 7379535393577343860780) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 8412697192288196706376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 7231871355800711905300) (lf 7181492323) (lf 7181492323)) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 102263641767994) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 109956934729780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1044912088490803208) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 7305658340891777351716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 1053968763756265483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 8412634131997808754742) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 1044926382142177288) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 909835988728627270) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 8265060165114212745244) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 8265042170506912530496) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 7305631306099873546252) (lf 6107521051) (lf 6107521051)) (lf 3359035)) (node (node (lf 1302559) (lf 900814489111822380) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1008918473160179788) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1044942875622146068) (lf 195719848296484) (lf 195719848296484)) (lf 3539313))) (node (node (node (lf 10000375941) (lf 109960223178824) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 126450682986548) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270277) (lf 6124994647185017716744) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 828755801064947750) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 837755296490618908) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8634058111277509328950) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 972878683709308936) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 1071984267951456326) (lf 3293455) (lf 3293455))) (node (node (lf 14563942549) (lf 8412697168098940895260) (lf 14563942549) (lf 14563942549)) (node (lf 9076653868811560468630) (lf 1008911876090413120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794701) (lf 1044931879968833548) (lf 794701) (lf 794701)) (lf 3227973)) (node (node (lf 12819095707) (lf 1035922479140995116) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 1008926169741606996) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 7231871356900223533078) (lf 128108608643271) (lf 128108608643271)) (lf 94567060045835))) (node (node (node (lf 1122313) (lf 9060401236) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1117015860944044084) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 7969687068957837836296) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 7969876236634862157862) (lf 16577781943) (lf 16577781943))) (node (node (lf 1450129) (lf 8043600157037493141532) (lf 1450129) (lf 1450129)) (node (lf 3288702993) (lf 900822185693216826) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587207) (lf 1044953869933281288) (lf 48934106587207) (lf 48934106587207)) (lf 3293467)) (node (node (lf 85231410240267290920763402) (lf 94563771777068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 8412634141893413404744) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 828747003763834900) (lf 15101321423) (lf 15101321423)) (lf 3178841)) (node (node (lf 15100813469) (lf 9150593961442522431532) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 1035947767908483158) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 6051252716781923729434) (lf 136904835916005) (lf 136904835916005)) (lf 94567328809004)))) (node (node (node (node (lf 1204357) (lf 136348502523956) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 900825483422728244) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 5534653800828964536328) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 7231916398394055458848) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112711552835717) (lf 1026940571136852058) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 8633941017687197483062) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 9150449837458353291292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347856932) (lf 8265123232001670463546) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691792317210438565960) (lf 6124994649384040972300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326251)) (node (node (lf 18143888187405) (lf 8412553061706957799468) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 9150593976835685220424) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1044926382947483668) (lf 15504023779) (lf 15504023779)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 1116994971229945914) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 5903624711100845686792) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 828759099465662500) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 774704901304713244) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1008906378532257846) (lf 3288719403) (lf 3288719403)) (node (lf 15101190345) (lf 828759097586614280) (lf 15101190345) (lf 15101190345)) (node (lf 3260681) (lf 999910180299456586) (lf 3260681) (lf 3260681))) (node (node (lf 10805764245) (lf 85767679016988) (lf 10805764245) (lf 10805764245)) (node (lf 135802102669479) (lf 9150485886046581620800) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (lf 3162431)) (node (node (lf 6375612447) (lf 8412616112101741101100) (lf 6375612447) (lf 6375612447)) (node (lf 12953575609) (lf 9150566957436944203852) (lf 12953575609) (lf 12953575609)) (node (lf 127558718603460) (lf 1044946174157078548) (lf 127558718603460) (lf 127558718603460)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1026930675532202056) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 123151745466420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 7305586267904576503816) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 85767544537116) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8634085132875273601078) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 7305766411889671651336) (lf 5839151123) (lf 5839151123)) (lf 3227925)) (node (node (lf 12416458889) (lf 8486511165991677591580) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 8486484164185122619456) (lf 16711688377) (lf 16711688377)) (node (lf 630813) (lf 7305766414088694906892) (lf 630813) (lf 630813)) (lf 3227975)) (node (node (lf 14966841503) (lf 1008900880974135340) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1117012562409111636) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 828759098526138390) (lf 131407277777063) (lf 131407277777063)) (lf 918820094950866972))) (node (node (node (lf 1138699) (lf 123154631229524) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1053968763756265524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 6125039683181291503624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161176) (lf 1044943976341749798) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 7379535384781250838556) (lf 5570207763) (lf 5570207763)) (node (lf 105564995961004) (lf 8412616119798322495546) (lf 105564995961004) (lf 105564995961004)) (node (lf 47834326425623) (lf 5682263784414951669772) (lf 47834326425623) (lf 47834326425623)) (lf 3244321)) (node (node (lf 120407060603027) (lf 1035922479140732972) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581243) (lf 1008916274136907848) (lf 1581243) (lf 1581243)) (node (lf 1008928926708908190) (lf 6051252713483388846100) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178845)) (node (node (lf 123708011454609) (lf 9150620983040286703660) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 1035951066443415638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425608) (lf 7305631313796454940698) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 155655) (lf 109960223064116) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 1008906378532012084) (lf 3422855203) (lf 3422855203)) (node (lf 125907571875973) (lf 8486529214475047567450) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 891813891624452122) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 136348770959444) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 837769591886659638) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 7231844327605877866504) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708208312) (lf 7969786166841337839658) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14161191059) (lf 8633913981795782049820) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8265060181606887161914) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 819749695819005996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1417373) (lf 981894675970048072) (lf 1417373) (lf 1417373)) (node (lf 123710025179297) (lf 1044923084412551188) (lf 123710025179297) (lf 123710025179297)) (lf 3342687))) (node (node (node (lf 1597575) (lf 100064618528822) (lf 1597575) (lf 1597575)) (node (lf 3557138469) (lf 1008911876090232884) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768159698950) (lf 6272523563778688778248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 999900283084193824) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 1053965467167572064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 8412616117599299239990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695943) (lf 6494001586253917896712) (lf 1695943) (lf 1695943)) (node (lf 3285391) (lf 8781541988576371720240) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 8265042150715703230492) (lf 85771907383428) (lf 85771907383428)) (node (lf 30239992635415) (lf 8634085135074296856634) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 828747003226963980) (lf 15101272265) (lf 15101272265)) (lf 3375413)) (node (node (lf 88521223397517) (lf 8043645201829859950636) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325111) (lf 981896874993287244) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 7969786154746709934100) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 105562176667712) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1026932871938015284) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 7305577260705321746440) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 1044931881579446308) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 774704903452196892) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 981884780365398070) (lf 4228243499) (lf 4228243499)) (node (lf 123159128408264) (lf 7969786148149640167432) (lf 123159128408264) (lf 123159128408264)) (node (lf 3260685) (lf 130857454469230) (lf 3260685) (lf 3260685))) (node (node (lf 12416458903) (lf 1053928081825890332) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322663) (lf 981890277923520576) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 1044926382410612748) (lf 122060489179290) (lf 122060489179290)) (lf 3408193)) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 9150621000632472748108) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1044923084546768918) (lf 1892455) (lf 1892455)) (lf 3473785))) (node (node (node (lf 188423) (lf 112159246417996) (lf 188423) (lf 188423)) (node (lf 3288653861) (lf 1026940568519524404) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 8781325793804024987656) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1035913683047710748) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7379562422871689527354) (lf 1450033) (lf 1450033)) (node (lf 5973385299) (lf 8191237149027105013768) (lf 5973385299) (lf 5973385299)) (lf 3277079)) (node (node (lf 972865490509791368) (lf 9150620974244193681436) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414164371814629402) (lf 9150593972437638709312) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756520478) (lf 1071984264059142156) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3195211)) (node (node (lf 10625612834976808796176) (lf 8412697176895033917484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 1035953265466703956) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1044931880639922198) (lf 135805726941383) (lf 135805726941383)) (lf 1008892087766876188)))) (node (node (node (node (lf 548875) (lf 9328820276) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 900822184887795764) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 8486529217773582450784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 6493992592248802672672) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1155085) (lf 123154631229526) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 7379562420672666271798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 1044923083607244808) (lf 13758980237) (lf 13758980237)) (node (lf 16577716415) (lf 882806693846089776) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013756563) (lf 864776895999770652) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1008908577555513402) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 7305577262904345001996) (lf 53332287348809) (lf 53332287348809)) (lf 3424553)) (node (node (lf 8043618172539877081226) (lf 8412535047308448284716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1053952271081717832) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 8191093040436098662420) (lf 1859683) (lf 1859683)) (lf 3457381))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 6778429477) (lf 1116998268757737524) (lf 6778429477) (lf 6778429477)) (node (lf 1035937878814244998) (lf 7453115184498247565320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076833839) (lf 1071984265401319456) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 1053967666190827620) (lf 385031) (lf 385031)) (node (lf 11611234445) (lf 918834385179476022) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 1071984266475061296) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044238822162438) (lf 918820091528314908) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 900825484228100160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 6125039685380314759180) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 10805813389) (lf 8633941012189639344172) (lf 10805813389) (lf 10805813389)) (node (lf 12819292319) (lf 1053954470104957004) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 7305766418486741418004) (lf 1876069) (lf 1876069)) (lf 3441009))) (node (node (node (lf 10000343173) (lf 918844284206678088) (lf 10000343173) (lf 10000343173)) (node (lf 6912663591) (lf 119852807913524) (lf 6912663591) (lf 6912663591)) (node (lf 14564270279) (lf 5682272789415183171592) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 7305793448880598712356) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 8486276978811053899804) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8265123229802647207990) (lf 7449600047) (lf 7449600047)) (node (lf 123159128375440) (lf 882806691161735176) (lf 123159128375440) (lf 123159128375440)) (node (lf 3211535) (lf 1044957172494745668) (lf 3211535) (lf 3211535))) (node (node (lf 14564139159) (lf 1026906483659030556) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 1053947873035190336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745549) (lf 7305703363693911605260) (lf 745549) (lf 745549)) (lf 3547567)) (node (node (lf 12819112095) (lf 981879282807242796) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 126450683002964) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 828752501456273430) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 1237127) (lf 1237127)) (node (lf 162730942447652) (lf 1026943867054456884) (lf 162730942447652) (lf 162730942447652)) (node (lf 99740291179273090748661770) (lf 7231817306008113594376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 127555698212902) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187977) (lf 7527091322972686172188) (lf 1187977) (lf 1187977)) (node (lf 4362477613) (lf 8265006138411358617658) (lf 4362477613) (lf 4362477613)) (node (lf 5973385237) (lf 1044943974328483848) (lf 5973385237) (lf 5973385237)) (lf 3195163)) (node (node (lf 972878685320413320) (lf 864785690750517292) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819325083) (lf 918844280784126024) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195727) (lf 7305586274501646270484) (lf 123710025195727) (lf 123710025195727)) (lf 3277139)) (node (node (lf 123705863954589) (lf 8412724198492798189612) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 1117021358502264916) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 999900282413105174) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 864785695783780396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1008908577555300404) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7305658338692754096160) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 126453166162006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 8043645207327418089526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 16510599358) (lf 127555698294832) (lf 16510599358) (lf 16510599358))) (node (node (lf 29139004465171) (lf 8412580074508629049372) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1116994970223018042) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1044916486805815308) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 2214830107) (lf 837764094328520748) (lf 2214830107) (lf 2214830107)) (node (lf 11732417495893935505438) (lf 8486484168583169130568) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024067) (lf 7305658332095684329492) (lf 6913024067) (lf 6913024067)) (lf 3424615))) (node (node (node (lf 1089541) (lf 102263910203450) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 981894675969933364) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 8781280757807751200776) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943823) (lf 7969741127546529169444) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 11611185293) (lf 8486421108292781178934) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 6494019600652427411464) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761))) (node (node (lf 12282224791) (lf 8412634117704157593628) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 8412616123096857378880) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 6125057699778824273932) (lf 52232909905995) (lf 52232909905995)) (lf 3391803)) (node (node (lf 2214846491) (lf 900814489246040108) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 8412697194487219961932) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425541) (lf 7453376399873705295892) (lf 128108474425541) (lf 128108474425541)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 109960491614280) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 128649974677556) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 6493929528659879837704) (lf 15638012101) (lf 15638012101)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 864776894657495068) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 9150566945342316298294) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 999900281473581064) (lf 5704933443) (lf 5704933443)) (node (lf 3326223) (lf 1071984269562069086) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 8486484144393913319452) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 1026926274868330560) (lf 12953526455) (lf 12953526455)) (node (lf 794653) (lf 891813890684928012) (lf 794653) (lf 794653)) (lf 3342661)) (node (node (lf 14966579355) (lf 1053936877918912556) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 1026940568519524436) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643239) (lf 7969741119849947774998) (lf 128108608643239) (lf 128108608643239)) (lf 9060401163))) (node (node (node (lf 4899086345) (lf 9328836692) (lf 4899086345) (lf 4899086345)) (node (lf 32438747504683) (lf 1035953265466703924) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206375243971) (lf 1044919785072312328) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 8191237165519779430438) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 8264961085922410414108) (lf 1204243) (lf 1204243)) (node (lf 532529) (lf 900822185827434554) (lf 532529) (lf 532529)) (node (lf 52232775721031) (lf 8781623031379431981064) (lf 52232775721031) (lf 52232775721031)) (lf 3326235)) (node (node (lf 85232590831888008332066826) (lf 981879282806980652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 9150503904843137646664) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 7231817312605183361044) (lf 15101321375) (lf 15101321375)) (lf 3227993)) (node (node (lf 123705863938193) (lf 8486529189186280128556) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 1053962166686400598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 6125039693076896153626) (lf 128108608659657) (lf 128108608659657)) (lf 94567060389932)))) (node (node (node (node (lf 1335429) (lf 136348770959412) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 918839882200645684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 5682227753418909384712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 7305703374689027883040) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112711552966797) (lf 1035947767908483083) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 900819986669961270) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 7527172387765978988572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856916) (lf 8412697184591615311930) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900403601495457864) (lf 6272568601973985820684) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3391789)) (node (node (lf 2214830101) (lf 8633913990591875072044) (lf 2214830101) (lf 2214830101)) (node (lf 12953575607) (lf 9150611991234194735176) (lf 12953575607) (lf 12953575607)) (node (lf 15772459235) (lf 6494019607249497178132) (lf 15772459235) (lf 15772459235)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 900825487650652224) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 112155823800372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665412) (lf 6124985639985762959368) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1076488969238724782) (lf 7010555471708161441828) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695889) (lf 6715389547731715719196) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1026920777310175286) (lf 3288719399) (lf 3288719399)) (node (lf 15101173961) (lf 7010555456314998652936) (lf 15101173961) (lf 15101173961)) (node (lf 3326217) (lf 127556906319946) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 981870486714220572) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841255) (lf 918839882737614912) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7231871351402665394188) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)) (node (node (lf 2080595991) (lf 8633977040986658373676) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 8412724216084984234060) (lf 12953575585) (lf 12953575585)) (node (lf 127558718603428) (lf 1044953870738587668) (lf 127558718603428) (lf 127558718603428)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 1035937872303685639) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 125351037157428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 7453160220494521352200) (lf 15638143177) (lf 15638143177)) (node (lf 8121147495) (lf 1044931881713664038) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 85767678754844) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 9150593966940080570422) (lf 12819226791) (lf 12819226791)) (node (lf 102157552558725185994768402) (lf 7453340364479616499720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3277077)) (node (node (lf 14563942537) (lf 8634085118581622439964) (lf 14563942537) (lf 14563942537)) (node (lf 136352328261814) (lf 9150566950839874437184) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366270349736509468) (lf 8191210129628363997196) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3260743)) (node (node (lf 1318945) (lf 1026915279752052780) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1026943867054456916) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 7231916392896497319958) (lf 135805324288199) (lf 135805324288199)) (lf 85770967351324))) (node (node (node (lf 106507) (lf 125353386082388) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1117019159478976564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 6272613635771236352008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 25233924184) (lf 8191327237512327004198) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 7527109337371195686940) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 8633977048683239768122) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (lf 3277089)) (node (node (lf 120409073885339) (lf 1116987273641361452) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532077) (lf 1026930672914825288) (lf 1532077) (lf 1532077)) (node (lf 1843297) (lf 6125039689778361270292) (lf 1843297) (lf 1843297)) (lf 3162463)) (node (node (lf 8265006124671624773776) (lf 9150638997438796218412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342723) (lf 1117015860944044118) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080093924) (lf 7305649328194964455450) (lf 136355080093924) (lf 136355080093924)) (lf 1116987274648551468))))))
set_option maxRecDepth 524288 in
private def p30184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c26f476f8f4e1e0a3a9c7a70ef11bfe3d386fe8d3f1f3434f46ad8f9a1d4a326c7b70c99157e3be855e89bf1dbc26f40178d5a005a354c6a9002d1a9635280168d471a8c00b469f8d3e005a7f8c36303820b1c1ca4fef81fe3d560338f549fd706dc7f54fc9894e3f227c3c0711f0d1a76045869c9e4f022c7934f2381163c8a778c0731de13bbe0778eee9dff03cc77f447d811a11f2052c08701490976038825c88ff023423f426580e20992130c07104c1097e038825e84c701c4131429781160a5a147c08b051d0a4604582908527022c1494eeb81163baa14ac08b052910b6039842c827701bc09d40a3810e028a050c0870141029e04380a680f701b403d4ee381123b8a0c4c0890311061e0448186831b02240c6442f80e610ba218c07308613c4e1f08f129dfb014477e4f5d81de3d727f6c2e31ef13fae04080fb032605d27f4c72d0e471ecc3914f098b123c22219c07308653f9e07984ca8e831e143a0476d8e861db2376c7cb0dd93f9603f80db0542010c0494fe381f204aa7f0c03108253f7e07a835706053f7604481d71f613f6e1178ee88e2b1c541414eed81163bb27ecc06d00a201ea369c57f03d502d636980b49f3f01a47cf4fd781ea129c0694fb181ea3da625480d28dcb3da404b46df8f4e1b7a368c065016a019436887bd0dca3ec40954fd5876a079a7e9c0831ee13f4619482309f9f1d6435b4fcd8f6a1d3c3a683ba9f971bbc3ad4fc980e211442f184309f8f12142654fb387a63eca7e2c0f50eb93f0e24284cc9f831d6c3b3c7cd0ecd1d7604582d101a5120604684808d4f02d4353812c8d9b02d436686d10f961ef435b875d00f2001420f4483811a120a7dfc07105a6034a7ddc1c101023eea7dec0bf01a20bfa7ddc0ff06523dc27dcc039012d3ede2c584ce8daf1b5c05a4fb58176033417f4fb38c1211c27d8c32304b93ebe36680b48f731f3c3dc864c9f5b0f642064f9f81fe06fc0418363065205d47cf8fab8dc21bc2350c017016a1a8434f471b8f0a1c6a3aac7bd0ea91d863a187609f530f041814f699ed202d27d3c057055a3e96107823a8d9f1b3c05a46f3841a1bca7d1c06501ae024c03c8fa18d761b127cfc0ff025509f61b1827c9f2303347c84f9d810609f27cdc26f0e221f1a394c7cf0e513e6617783ba9f2f03c41e38f8c8e6f1f3c39b4f9580ca03740dc81e702563e4e37086fc9f2302ec1814f8f81e20c0a215c073094e0f6421546c98e361e143644f8d85a60c0a7c5c11b169d3e263e187489f0f0b4c12e4f858e5a1c463d98710920f241c08d8b148e8b114426547358e6a1f443a28f8385ee0eda7c0c357069d1f0e3e287c28dab1b5405a4f7f86160c7a35ac3b70d6a1cd27bec30b06391b6e36d87cd0d713dee18583670e6a1f443df867a9ef312ac0694f6781c63d9a798c30b1e613dde13f8715816a1a8438a47138f961c4a7bac20b0b96094a383c7bd0e0d3dce37e86bb8f7a1aea7b8c067016a1a9c0994f31863a3cc41b34f119e7a19ea394c72906391b0e3e686c28f13193478887889edf1f3438a4f6d836e06547b5c0b5012a3da636687cb0d813d9e043804d01413d9646788e7046a258a7b1c6d101693d863de875c9ebf0f4c27f84269ebb01447814f5b811a3d6625280d29eaf1a9c05a4231846202d2370c7bd0dc91a9e37287bd0da108c635386d2845b1f2c3704229845208c4116897a9e8f02d47a386b68de70b7c038833704b91b9e3d386f28d4f1a9c373812a9eab06fc09547038f961c0a377c7cd0ddd1d663e587588d431f34367400982ee1bbc37986a10d4e1b3c3b580b5001211b27a9c6f30f4e1daa7a8c6f903d13d3e05a8f470df1062e044818a9e9b02ec17d47098dce1e9c3844f4b8df63d263e686da9e231f443db424581160912385c08d1e211aae355870a8f3b1f3c3ce424585b60a4a11ec23d003e09120c7c0890212063a7a3c7cb0d993d1603882df041a09723d8c07105be083412f46b18d621ec27a1c021006608ea77ac0531de91cce044818e8d671acc3994f319e621cd27a0c2170432196a794cf290e693cfe18f8f3d8f823cee3e787288d5f1f0c3578749076d3ce6332841d0a013cde10880348d6b1ad43a24f3587720cbc799c7450e631f443984f318fa21c9a797c9ef0aa6274a796c309049e0cb23ddc7bb0c993cae33586949e531f443df47718fa21dc2395c7c50e553c9e16d828e8d3b0b6414844d187ee005c3a887cb0d39131e26380bf09a13c9600e803108193c8e10782ab051d3bde1f08ef69e43023425683e109053c7e05d80bf0af91cf63e5873c9e3b01cc2154f1b8ebe3c663d386e69e2f10b42eac5d50bbe196a78ac0c5019600d2108c2110426196a789c073095a10aa788c4af09053c3e03986830cda10ca786c4b701a53c2e08384e49e1312a4783c1d10af93c1601881268eff1f2c3bf4f0380da118c03d4f018cd61a1a77fc5890952133a77ec06d01da01ea77dc06d08ba01ea77cc66b0ce217f277bc08d095a11f2779c08d07b63bca777c4a71ddd3bd603680ef08b201ea779c48d094a11f2778c4a708a610aa777c453099d3bb616e82929dd708541474ee98cf616cc773c7c10f171f3c3c54ee5897a13140694ee382220622770c6630cf93b7e17986449dbb0c3c1c683649db70bcc1514ed9849e09ba21fc41d087d) (ReplayFast.packedGroup 6 0x1f1a87bcf3b1ef943d63e1867aa1e7023404485710a8d43c600d802b0475174e2e9865aa1df09ec1b4860d0f1e1cea875c0c321d543b62c985b2a1d702dc18146b3803600ac120432f865e1acc33d4fa18cc60cbc33e86b38d661f223cdc03900f23e843cd480582362012874c0c3016e0bfa873c2d9042a097a10ec0590149086e10d821d0cb5439604182bd0da9438e106825e914b2294870c387014541061ec9040a1bf12741e985cb084d437607f86a6a1b7021424d8764a1b3036c0708c20a1af039c15480a4a1ab07541bc818681e303c4869c1cf01a543461e382fca19f03c4866c1d101a5432e25a8430a193129c26550c7841e0a3a862cd5b008236b2436c5b5109f3b9c33d43f587ea213c1f9886c87eb0fd41f7885aa187190c860c6b10f8d2b862c8859515c141a6834841ea17f14e423650bd8c1211ba85dc6e70d8e02520bac1bf01fe05d285cc2d507613ee60248fb8a16f022c16d80d2a16b187479050b389e2147236dc43d09e21b6c03c50b181f203fc67e46db8db6047a857c10f0e651a9e03386a69f5703e40cc81bf02ea3eac09650ad80be16ec12050ab80be00d2854c5a7214f19d432d50a5857a081414d827ea147074c084813a882b12b420a4f5783723d5c09850a183aa0de416d83b0a13f0de4793430581ce029217ec305017a0bf284ec72b0e91426e2c6852709951a262948688a12b16442d9508b8206061a791c2dd1e4522e61ae8686882b0f84216440b8816008420a48b58d621912452c0e90149227e1ed840c87bb19542df85bd00be0f7420648838b3e186a3ecc4790a8518460bf85448c1f168c2d0803480fb42544528883113e15c43079095114a220c44f85710fb201f430848958ca2150a438c6610cfa20ee7c483b883df07dc0f780d28c23184441d88708c2311e42a386110a85183e30788950ca2150c44f88838a9a220a44ac6970d260b8c830460f916a183c34b869309620b8c31f460f8ca2197433588951172220c2a6850d113e19f42a287c10e6e1e74307483b8ab2220a308c6510d2e075434982e30c6e130c069460f810a020c30786110c4a192c34c908b06de20ea84cc38b0771425e144861ca12b154c441509386160da2848c20f0521423e0428083211142363e1879ea11702040418368a113164c3085087810a12743b25085803a08ea841c1b701fe14e4004508187b2112478e507f80b2028a83ec05b048140b6079902ca0f707440798f68a0f3019c27f87b31e3604ca83bc22d0d8141d60ce8092872b0b041da8394a0e7169430d507185820ed436a8741072941be06d8487008a025a836c0db090e0114372506b807e10e421090699f9e01e2833ce9f1d4610f474e4e9f887210ec74f5045808e4112832c04d0145418e16b9061895618fa82fc1d30212061a771c53d1dc5417616a82fea0b7024c80d81e89df703b40298efaa0b30714194812aa0af040c0e581a5030d41560c3818b0222150a829c2ff01a2132a2f3c52f0af917962f285e70cb51dce3a68772a0a319cc34943e587ca0f8c32d471581060b1c1b18714a09f162c263504d85aa412e1e09042a0930f7c20650478afe133a822c2270239410e07a8302a083112c216503f832a079a81ec06f03b2034a81dc07920733e8404a4f339e660eda7a8c22d1ea140de2cf85bca06b0b5c17d503385ae0bfa818c57f0af940be1648f62a05b16240ff502b83ba0ec2814c363038205d2813c2d503ba3ec2812c1dd1e19408e2d28620a0430f3420f501f820204ea7f6c1d900de3fb280ec1e9012a406e36186faa033005420f501786920d0432d5015896610ca786c2e31e19404e2598430a023167c310500f8dba1b12806c3d9201712cc78e50098dda05da803c55503d140161858364a00703bc78146c9853a1b22800c4a71e393ffe18e8f3b0e8e0eda7fec12d0e12094a7fdc12d1e321a927fcc4a709913fde2e386029feb00cc2074ff39e6204727f1c4ff02653f5e3b28f509f7716142674fb989e2047a7d9c12d1f5605da7b6cf6d07613ebe08f86df8dbe1a927d1c02504753dee1b083b09eeb3df432687269edb0b8c3494f5f8b76104278bc57f0a593c16074849301491b2604986c904fd0f7e1ef83dd0cb51f4607984c886a71a04301434b8696194c1a9473f8d761cfa368c0710da1002604280088f9f008478246e580fe1b923e6c6631ef51f2e06c8f6c8f8b01cc78b427d810609f23dec0851f6515b6251856c8f770b2c7dd47b780d63dd23d9c49b1ebd1ea603f8fa28f4f06e47f147a180e63f5a3cdc07f1f711e6602d823a80f3019403c4175810205d204bc07f012d026603f809884ff020c13f4177810205da0bcc08102f1108e0358422884301ac210409380fe024a237c08508dd107e035841e884f01ac213442580d61092129c06904a504ce0338132825b019c096412f80ce04ba098c067026104ae033812a88db0214236409580fe0252141c083050511c604284708503020c14047978f8a1eea3c9c7c50f2d1c3e3e2870e8f1b1f143c6471f8f9e1c7a351c7bd0d451dde3de87768dbb1ef436e47658f963eba3a7c7cb0ec91d363a7874c8e5f1d3c39747258e9e1c923c7c7b30f411e1e3d987988ec71ecc3b147858f661e3a326c7d10c991e0e3e8879a8efb1f443c947438e861e1a3abc7430ead1de63c287a889bf)) (q (ReplayFast.packedGroup 6 0x99c63e8c551bdf06e40f54c2380e201b415f82bd19491fe603680711846099c61247f7819201b40128299051e389c611829b184d1fb60128c490be2124c24691a307ae335c2c480c900e601bc03690430ff20dfc6f787ed0fee3a841508c9d18a613ec65047ed85ee1fb2759cf1121fd37be039807100de01b40318cc3194e331c6408c57198a30a40dc84fb010a126406c919d197e0dbc1b68c6b196e0b1486e47f99892468c1eb8cd70192410c01285f1092601b401180190ae2049c1c3828f0fe637bc03687f71c4e3a823f9c7f30a9a1fe2750c07300de01b46188c2d09f63072713c29d054232523fbc84705e61fda704c6330d2937be6148c97053e32da66bc06d19ae219e0a9858c87af468c624806d07ae16140ad8cd687eb0fd443383f110fd36fe339916e87af468c62483d7087201cc2c28dbe87af468c624858507ad37068828f7e87af0f5c0ad81551c4d0f5e03983d71b7f056c75c43d7886a0f5a6accec9209a3a821ebc3d702b63aca1ebc0dd00e201bc031802700321034242848d0926056c8078e091cda37bc75e8d5901fe06fc1eb4db9845e20526d9c7c11b373cec87f4d8f804e00642064c4980da01cc6248db900de366c8d14c49886a032c05c8c490876363c6df8fbb1b81363e21a915d086a312421c8d8f00de01b46cdc5850b12059a6c7c0711b3636cc7af82691b1d311606580b909950f5e24c824d832a09321eac06d00e230fc06480b905960afc6228fa918810cae2e582cd1ec63d84213801307ae0f547b8832b064e46c633c8c4b8c9a1efa624c06d189601bc61c8c43235646c461e8161189213ec2c4888ca36301b4625806f03be466e0b38585233546be33885f2a08f032c05c9046a35b1d7c7b08f191ec6002c09651ab8afe468a8d4c59d0b7d45d68ba8cb4a34f1814301859d0b851f2e04087caa34b1d9c382507d8b2216c22f8c5bb20f917b62f8864f0bd9468e21a915c9ebf009c00c8f5ea01f008c00c81ab024d37f62dd915e849b01fc01c80950d8a1b043708765049a04aa69ac19d201d34ae6958dfd033234d2695c19d032634aa8d0c4790c35467e15a82faa33b0ca41658f56a33710d48ccc84b0a59465e1e9846ca32b06fc86e518d8e521f028c4c22f1ef930ee8c18c3d1836065461d5183a30630840cc8c68a30706740c98c1ea01f0254807811ea2ff19ac3424f3989a63ce28bbc35d1e011a1e337835b0d0d3ffe1848ffea2d30bdc1dd4dc989f63722835c3cd20d538d6039807100da32bc456ce3504da396a425d16922ee19ac8bf868306b6462442588ad0cd61a0c8c18019004a090406480b900e20c0c421880d10fe0bdc8c0c22f1c6145ae8b588590a1622328b5c5090a2a2152456c66b0d06212c8c180c901720c0c45682f71092142442348ad80320094120807300e201bc72d8dd11c6213ec408822f1121212e456916b0bea212a8b5d17d0a1e209a456c8ad109700640128241019202e4039806f0606212c134826b1c86373427d9181104d22b62fa85fb22d5212e05c80c9060601b400c8025048222b464b91811042093c17b884a90430bdc41048ada3024634117882b049e22b28c6c803049e205a8c4c66b22d21a0c8bf80c9017201b400c802522ba17ec1818241231a46248c9c26704d2331a8c8d095231f440418e518d8032009412080b901920c0c038806d231732cc71b826d1cb946260368ca104d6032400c80252086460c1208e44a30f0e2c1aa5183819602e48c151859102093c41251838bf6133a8c0c0cb017217e42674ea984d6410c7544de584d637928bfc35d22ed45f6414824f114545ee17b8846a2f317ec1205177a2d23c02413c893049e209a670c06f00da318c1948ce09daf3a1476985cb1dad45d61338cc8a2e7032405c8302a2e321242a98842a2df01c403783a706220d528b6c26b04d238f28b5c823049e21828b4c52b22b9459e414855310494596039807122c716742f74e4980e601b466882691c914586039806d19a209ac748515f80320094120515d819602e4267439583760e5279ac1bf03823cd28adc6550cb2087a78ac3cd086e107a216cf150859456625a842c8c47169431151578bc6438a8aac6350b4a17a28a9c49122a30f6c23e514f8ce61a528a6c2c301b63d8a8a5c53d0e6545267a0825ca28f0e0405051458a7205e28a1c1bf01fe04ca8a0c3e90cb544fe29f8ef6a27b0b14129513b821a04ea89cc0e300f544de41d867ea26b06ac84551338962184c1f4847ea2631e0c393512f80de01b40fd8166a25b01c412f802b01a544ae3e0878b0b6144a63388692a24f197c33c512587e6448e2c985b0a24319cc1cf8696a23f192433d511d839e42da791c59f20223c8c30d511b88f21252886c59d221944662df85bd00be227a88bc6270b2a182a88ac401080e00d27f0c01d1fc1444e6548e650872399a888ce551cd21824738510f8f1a1eba281c7710a0544362fb85bca2170e2c34a40c5818a02dc26751078632196a6c0c5290d0d1f866c083850fc2156c43e855121e621e23f3c08d01164044043802d0036441a3f0c7e70fc215343f2d0f30fc9442631286989b03155c1c285530fc135d66c08d75032a3422883c495097e1042882c72f0f9219f2881c5b322031e1439650ff86120c7a87ec3091e220c7287dcd7d032a340287cc67b116a) (ReplayFast.packedGroup 6 0x310c6688ccf093e311c62c8c2b03623ae262cc6cb019602e40368063004601fc06c80450dae0b2c16284cb199a32e424280950322065486a8c6c988f01b40398cd100de316427f849f1b5d0f56195800300e601b41ea815b188d0fd621a83f487ab0934195800307aa0f5a626c67f1873430432043d580de01b41ea815b18710f5627f849f037a01b46b48d6b189a01b40318019004a1a040ad8c1b07aa08ec03f80d9070602d41af8f19064604c26b5c019004a0adc11d4d69886a35a40368c4d82b6313261fc32b000601c40368ca902b630fa195c00300e601c41958d6b1cce056c6cb4d6b8656000c0398d6b1b563ae400c8025070e08ec7244d6b819201cc0ad8d6d078635aa6b6d0431ad709ac6d24d698d02469a669c2a1012d219e2c5915c8faf16742de44458f8e19fa195c43907ae09340018435019602e42228867099e01c473284ff038e127c28380630b16388c29480dd0fae09ac44c832b218619fa433c003049a10e4038815b1b2a39441358da2888b01bc6f5815b1ad9093621a802700321034433800302b60932180c06f00da06f40e38c50849b12141eb8cd3093e219c00185610192031c05c807100c6468c6b481c709fe11146b58d9d091a124c2c58dbd1a2e361c04280d7049a09ac8ce8d7b1b5236c41b783c306020e1c82a4d6b80da31322b5c75f0ede15aa222c3d719a6000c4338d6909fe0fb428386811ad611143b187c70cfe22626b5c0031ad6219a6dbcd031b1309ac6834d6b8d02394421a86050b7635ac038826b04da36226b5c0711b2209a46c64d69819201bc6b487f91ad535a6037806d187201c41358d689b5f1d0c2b54da784f63b72669c86700060f5c21a91a302b601cc2c5802700323614669840c9b33031c01187331adf0e040c44cd380da01cc623806f1ade03740e380711b2e15fc2b080c700c6121424684931b6e343c042849b007209346bc8cd320aa064480e4cd380da01cc62380dd00de35bc0388d97019202e4031836106fa0dfc1b783011b5e36941949070849b03741264867886a000c1eb80cb017201cc037802700321034242848d0926219c6d58ded1d6a355c0e3849b099e01b40398cd101ae01c4733806f1bda018c2c58e25201e09347034867886a009c00c840d091a01b41eb856100de219c6218c5919a613fc8078c6d0a8e14e4444486787ae10d42b0806f10ce369c6f884ff1b31369e433843507ae1584038806f1ebe366427f8dd304d2373a6ccc02700321034246900f0a8e21d42a6888890cf10d40368003019602e403784cf0b160592423c6610cf9093607f824c85f309ac6f1400387ae211c624800305f2468c21d88671d0209ac6d348678ac201c44338d98908f0f5c17c91a30ac201cc038884710ce365a423c3d718920be48d1856100e6211c4338da4908f09ac00146e59e7e19ea17cc003189201c417c8e6b04d63a4a17cc07300e210ec8b08e66800731241eb8435019602e4039807100de01b47298cbd19a232a462c8cd5093e13dc21b82bf038e333c8d184cb092630ac0b684850fae018c0fd884705e60be437280030d4d394e8d18e5307ae3a062b088669ca731241eb8561086a01cc037806d1882311c6218c3909fe45ec06580b9099e0f142c64c49819202e43ddd04307060bfa3cccecb087a3b422f8c43908763b321ebcc4923460f5c3dd87990be210ec037806d1ca605b4728c0c90ff117c61eb87bb0f3210ec21c80710be239d41358e9e8be30f5c3dd8799087601c42f88e379d0209ac75545f198920f5c3dd8799087601c40128e371cba17c41348e449c6f31241eb87bb0f3210ec03880251ca217c41368e369ca716240a98ec09ca309ac3dd4cd7a20216d2622c43518891e661eb80730f323b443dd83d700e61e640388e7b1d6e032466b826b1e2137be247847c99af0f5c039879918921eec0388e7b004a17c41348e508f33468c62483d719ae1624037806d02da1eec6248def00e601c473e82690f32394a6f7c7bb087a0f5c06480731bde3b24788c7f920cd3b2603980711d7b09ac7394def98921eec01285f11c4e37ba75cc0230032049a750c2f31099389e173826b1c6937be03980711c4e0f0c6f74e2780e601c48b98def9cb633a61348e4299af01cc4338eb88f7731248d183d719ae01bc036858902da10d406580b90f76132a611cc710fef0dfc0c347d599de10dc67447bb98920f5c3dd87990faa01b46508071196603243fc8267198d1f563cc80c900e601b43ea8c9d0fee330c3fcc3c320851fde038807300da099c65747f384ce330a3eac43500da10dc674806d1936469c0368071195a032405c835d0606099c66047bb98921eec3ccc023003200943cc8387024d1eee8d58c4923460f5c66b8485091a124c3dd87d5019202e43f9830300da33223f9cc49004600643f98381024d1fce24987f71892468c1eb8cd7004600642b88127070e1fca3f6c66b0d051f562c4837d0fda1f5401283830f311fb603683c319911eee249848d090a468c62483d719ae16248d580c700e601c4037806d004a17c43f6837d0faa0ef41e19135197e330c6538cc71902315c6628c2918d613ec24c80d90f751f561d983830fee01b486c80c900e601bc0318025051e1f543fc8c231c4e32746298c7b193e06e46f784991e9d389e038806f00da010c04b86c70dfe))) (q (q (ReplayFast.packedGroup 6 0x1c403680630ece1a7c237860718623164105820519253166038806d194a080c64a4c31819200941578290984f02e400c837f228d002624c80f90196031c038806d00c632b46438cc118de06e407082bf0326002429b90830a5e07a48188ce687eb0dcc0b080f9086a032c05c807100da1254264858507ea32b46608ce7057e13fc64387dd8372038435343f5892a031c0118019004a0fd43ee8d9906de150c0c38655070e08ec2e147dd822a01b48c181b30fbe0fbc3ee4c1f838e13fc07082bf0d4d0dce040807f01060324063806d004600946188c1f184e0dcc1478387030d30c60408085017201b400c8c2d114a123c63942098dc6082436745378dfa1be437087650413106c09642079e36109a013c027049a10e4195844302c201c41038e191c2a37f47068c4904da3842103c44301921fe4013832b0886081c0b0826b1c4209a46fe8e0e840f009c12684390656110c0b0826b1c39009e126843900060cac2218435019602e4103826b099e06e406e803b01f2032401380190afe161429b8209081a12141eb8c31078a41646af904d1aa530c606e80c901721b8437e81eb04d20ecc1818d551ebe34e2104c1b901f2082437086fd03d207ac0ce83b32086353229bc57f0372037406480b9003230ac10486e10dfa07a40f5826903220ecc0508303056e3902104c3c520b23562103c1b901ba093421c800300760cac07c843500e245742c28529040e08241e28c2b1ced08262bf80dd017201c400c86e10dfa07a40c880a30142124c73c82b7234d081e19585850afe06e400180f9049a01c41038d3f1cee06747a883c4840f0cac2c2857f0372141c00180f9049a10d40388063004e00642068485091a30c462c8f5f07ae350c6a28d3709320f4c27f83c511321b8c375867f0ece1a7c3b087c108da082410387b30a6e197c3dc4c5981f2351c742882f20ee0f12618c07f010a350a3f1c4e50cb50cae001811500de01b40b38003022a468c89785890afe093419580f90fc6093421d80c900e23aa473f47e3838e127c27f83c51b5e1baa195c0031862093427d832b234607d43f184fb1022046c43a432b822a0caa618c003022a01bc0368167049a000c21a80cb0172133c07c80c7017201b401180190afe162467981c7093e13fc1e286eb03ea1d0c3f185650a5e062463a81990a7230c46788c47891e028a128c04100fe03e40dc882f01b21b1436086e10d461d94128812a9887162c0b54867891a132a221cc43086a032c05c8fb700da000c08a806f02d50f160e384ff0259093612683c5086a219a126c00300de0934036811502d509361e2824d00e6311c62c84431d4a01cc0388e5b04d237f4721444398b20f14126807300e2110c1358e7c98e3009c00c8c6d891a1032221cc471bfa110a62ec2a10125316612683c5188e01cc038816120ce31641358e7a98b301cc038843d1d79311e1e39172878b01cc1e28e25188e394470f4c47849a0f14039807104d6385a621c003022a30fe037806d02c930b606380b9004600640d687f701410f161e281b900de01cc0de8df3000601b408a919a878b10d406580b9078a133a221ce2700e630fa1e2c24d0006045421a80b900e600641e28443114a124c1958c2d014214a415a82b7234e389c7524c2d819202e40398019004a0e1c17f823b1885110e126800301ba00ec37d86c3086a032c05c8443185a3f1c04a4c439c4e30fe6748e34987b00647d142fb87860bea616c073019201c46ab8d4104d61fe46a744438192031c05c807300e2008c0c8819d1a5635040c3826b06fa0dfc22143c58afe093400180dd0192031c05c8073004607a40f58191033a0ecc1e28d2b030e0dfc1b78d5d076a110e17d8d4e878b02e40c880190142064c063807300e2008c15b837f030e37fc1348e02849b01cc0368003019202e4668824d078a32248d1844301b203846168cc30786467a221c57f088520be0ce882e909b020c105869e905f036404a43c580e601b41e2816119d50f160368073086a21d42788ce3187a0f14036806f0a0e04540b343c580da01cc0378c5d01f201c465780c700460f14426812d0dd21d0461f8c71030e20bc1b08cdd05960ca41cd4c3f80da01cc0378c5d01f204b437186c3004e00642068485187e124c6164c3f80823eac0cc809906c20a641c44c3d886a21d4039806d09e2338c28a8c3d187e01b40398c2d191203642214c3f83ea45aa61ec4351857009c00c84930819308e36e86f0905f031c011882e909b01b4039806f18ba031c01181c5037e3374638882f83520dbc0c3444380da01cc0378c5d037203e40388caf0192031c031844303d21bf437d86e10dde1e9c82c832319ba0ef41d8836106de3fac638444380e601b40ce8c2d018e02e4039806d004600640c88193184602821ebc19d20390936126807300da33ba195c06d00de059a126c00300da01bc8d1824d022a0cac0b343d58082036469a432b80da01cc66880c90a0e1a0422187630f8e19fc19583572086213417b8cc2865701b4039868100de31740388caf105e0ca466e904d1986032406383bd07623a841bf87fe849b01b4039806f18ba16242c58ced09f233aa001c435019602e4267832b000609341ea806d0b16056c61e43d5849a0cac001806d0b16320a126cc3f0afe0cac12683d7086a01cc03681bd07aa) (ReplayFast.packedGroup 6 0x144449e4d8f8a222e9252ec50d14b9361e07480a29af70e2c1db4d6d84420c726b5c4e3030a15124a7c50d129d35a6252847e9abf0e9c33986969abb0f84256847e9ab313542698bf2929b14344a64d5786be05926a9c3092319353e33685f29a9b12942414d458006218a41fc003107d350e8d385c49a8303bc03d4d3f8a962d2269cc4c101a534de2888bcc8f071e0c3d540098b2a197c0044d358ce216742f94c4f8c4a313a68ec50d0a322e3a679c405221933c60e98109031133b68c6867e99cb17d42ce8ce499d717d43eb4ce98f3a1eb43204ce78b26316a672c66d0bd11c9e393831c99c7144428d8b7899c342741dd4cdf8b263f6a66ec3bb19b73e2433d4cd380420902668cc2b02d9173620e85cc999f10142e14ccd9b663b82662c83b1dc132ee20482390b8532e60e580d29963019c7ab48078006201a3edc0030fb532ae0018852994b085416c8296993f19ac34b4c958206049a649c5150a2e14245c84c8d839607fa645c0d920b532260ed813a8d93036c364471583821c52104c0e10411009e06c8026990f01fc8a64c8581ba07a23ccc1c720f1141633085048d3b021c34e40438086334a2f8c5f10f31320e0e1914481e30b540784c3d808241d213ec2c704f91ef624c87bc8adb07242b647b785921eda3d9c06b0f651ea601c87a8842f085c61e4c7f83ae05d2417c041105d229607488a498eb074481647a780ce1e9a426c1d7109931ce026913898e3075c7714c6f85b23baa634c17f0a8d318e25b82dd01a531862fa86850d0617ac2f482df066e12cc84085c118bf083412e4c5d86220d3262dc22f0b6531661ce869498a30e7c8a74c4f8716453a624c22b2129311616982628d9b00bc00e824080031b34000800f20d130f619a8260986708341304c318b3e16fa059c0b3084930be32290c10cfd30b632c83509857407c0b74c2781d2029a612c4b105ba185c31f4c21841644f260fc05b024d24ce2a689328a0b143426985049267156c2ac8932983b19d42ce85e8915b03b4181487b8b6a443c321484d8222452a34ec06d01c63c322f3c04d08c644e229bc0e320c9110e107823e8833176c8ac43f5842a1a721ebc5bb00be0aac11f4373915a09ac674432ba0a20ec2180c5ab08ee186a17dc2fb117a08bc46642fb844e08ac47242f985a6097a128c65f0b2244ac33d424d849a21ec2888874849b145c286888c8013312c33d400380060024126806f00e2094421d8dd718920be2128c06f00da01c46308c55086e316c6328c4918ae37f41338c528007000c8d14209833a3172001c009049a000c10485850b1601c4037825105f606f46ec8c491bc90bee037807105f509462c5806f00e2094417dcdc3189209ac6e24251887210d4038806f04a20bec6ea8c4904d6377a17dc06f00e230ac68e8c4904d63482128c0dd007615fc1eb8485188908262c2858b00de01b4004824d000610d46288c63060209441048c1c84a3127c037806d0172006461588a5185a316c242848f189e0f3462f80fb032614e42368f5302ed0826037806d0012162c2c28c63060231442bf8003008203640ce82090532416a104c06d001201bc0388c550886032405c8c3d18a6099c17d8c5680c7069c051402780820f5a004c003049a0cac221802706e6018c00440cb8d0214b2031c0cb086a05846c784851892010407c807100da018c63e81b901b20f5c2a98d3480c7023c21a806d00c609446408c8b21b20afc24c83d30412071c64685852331082603182510082023c03f80f900da008c118820906521b0c4268c85012a31fc0c890d523050946020807f01f206e406c8251105d032e0b080f9086a032c063807100da018c6158d8f185e30846128485010a12641e981b9189230a407082bf0fba082427f8767186611b41dec5850bcd094636286c30dc2082409680b3083209421b9c009086a31c20bac53f03110026013832b0886000c1268c490012468c0b0837302ea03e42bf8585077a0f340248c45037201b4242848f07ea02b424f83d718650fd6038806d00c60fd4653825118510fd60dc80f900e201b407083d7184a307c61943bd837201c40368cad1982339c15f80e109fe127c353417581f210d405c807100da006463e8c81057e45742c28c8d038e127c27f86a721b2123c4524009849a0cac01383731892110c0b0800301f201c40368063001205d424c83d3077a32b46438cc119b60afc0dc80e11fa10ef607c807100da018c02483bd18fa320464282bf038a416419482310dc6436434f884d040631fc7d38c7a877b012407c807100da018c0dc83bd197e329c82c832905961b8c118869f109a03641018cb718523e9c64b43bd837203e421a807100da018c07083bd196a32ac34083b5058214dc78b81ea877b03840dc80f9019602e403182bf04621f7427f8fbb19c105d621a807100da018c6458cb1198a337c0dc80e1057e0ed429b904703d50026126832b004e0dcc624844302c2000c07c80c900e201b403180250012322c6588ce5198a06e41e6804901c20afc10486ef0d861a7c42682031976327c1de909f051e31cc1b0819302e90ef614c82ad20ea30ba004c443049a0cac01383731892058400180f90192031c05c806d00c6006424c83d3077a0fd461688a5090a00240248c2707620c8c6b58c310dc61e9c7f78c689863)) (q (ReplayFast.packedGroup 6 0x484e90987af0f8619ec3308acaa4272a74908c2f70c89483e3128640a41b19ac6c0440d80ba1032905c1cf05c603cc7bc4ad58ae22b542a68ac2907720ec33d48fb91f6156c56150cf85ae433a904c3a30742034a903c61d18de17ca902c087011a1252898c5f119e9044e32886530225038e07180a4968344c45a08559168d21ae2a6855910d5480e2e285bf0b421032771c6ef0d712dce77185530ab22dca649c6750bdd2b7e6498adea403168c11b85bea3ff0c5439951fd839e06ca8c3d1870d5d47d613d82a2a36346c428685191661290e52191ef949e153c51f51318a9a153c59f4e87a26218326f6c2271bd938ee14d83b69aa309d48f74d49811a47d269dcd3b1d0e354414f8e449a7734ec14d82a11a9134ee69d829d1c7547ee4d18553135146f60be91bca3bf167c2df91df23f3017c2de4f4d819a3d328fbc1d50e6542160179084a3eb0f6c01a51f381f204b28f8c2db052d47a6304827e87cf0f9c23e4c939926146c8f451ef8c4a18728f6c2df04bd465627f91949bdb338c84e8f7c97f337b45fc8bdca3d705ec2a251e9953e2a9428b8aaca3cf194474251c98cea476432d516d807601e264cd1c9193245b471951e5844e09ba8f1c2271ef947864dd85171369477e2cf86211f4a16fa8ecc31323b13c1602c8f04a3bb27044fa851513b1476e0ed816ca3a704d40b351c9a3a647228ecc3150069475e25484c899df319427f8ceea3ab0b8412f51d384da099c6544ec386be3b0a8e8ccd91d2e473e1358e6ea39b19641a64adf95be2b128e5c51915ed472672b916d1979471e18c83de800301ac0004105820a041c32d51c58a561a0a8e1c1110cb547062fa866d0bdd359667a87a91ac946fe1ad834c8e2b082c38a51bd89c615128ddc38d1ffd46e638986f88c23184463491b789c211fa8dac66110a946ce68e85190a1a26da68ec9cd0a2626d25e8cd1d1706144c5e851b1965e144c5a251aba35614642868b86a3572f242898b7a99af335c18e51a793fa08d453f51a38b26182a8cfc54d14ad2ac62a6855915612eee2a685591775467633086aea33713542698b52a33345042da518f8ae218422e6c6270b9946363368525230717e434148b98a5222e28bdd17b0a9a153c5d8517b97ba15645de4ded89aa37b28b9c4c30976034a5f4c55317d139de73b85b2888b11142d9516f8a22145c4e645038a061efa8b5c6610cc62b1a8b0c71f0e8d304e609855317d545768818edaa29b1d3c36044458f0a1112567c54d159d37963318de4a297127423651478cf23b9c8764c058a9a30128a2c0b50ede15928a0c7910f161d343d6913d876e3e8c32149e58a9a279289cc5910f7144d62a58553139d44ae2c9860ca20743b43928790a203154c52950dd8aa6152c5bd50d98aa6152c5eb5099845e4262853cfd10c8942666d5910121d9420e1849081846a41e68c790ec9f9b3f34322507785e63b7c7e883b6a0eb443c32250698aa6295a832c5950cce189c82dc24f0b9d34e6257857c897312e469c5059a2060c72828cdaf1385411e1178309232140c61f28432a05b14ac807c5fb0fd93f46358874a9da310747684c618b3a31827d5c2f7185d3ea633886949f4718941c58f2a9f130bdc4d04f5f85e2190a7abc2f1185d3d4e7a4875a94cb29942a9854b149d2996528854d14c93d4688a85bc9e9f0bdc3214f4b85e6190a79fc02f006613923bec77d0f550c5e01983169e2f154c2aa8a3e948b29442ac8a44978b2f142a9855517612f165f2855917893c46257847e9e1b0b8412e45c18b3a17025dac50d17693bae00f803308193ba62ce90a69dc72dbc2aa8b7c9d930bcc3574c4b8cbe165462591269d83198c32f8ac09be70bc46f94ebd85e20a8a56fcadf0a2a2ab26d9c3090cc60cb2671c2ef076d324e55e851915492d662a9854d16b12ffe5ff8c9319c63af218bc02f09ca0c5a5ffcec11b662ffa760cbcb17ca144c5be4bff973a142c5ff4ebd97a6143c5c24eb98b2a189c3064eb78b46087a6a6cd4d09293ad616882909d53047c7a581e89d430f6c23f4317862e168c32d4e9f844e0c72742c5ef0bd612d478e4e81844e36aa4afc2f3185d251e4a3895e9cff189432149478aa6155c4a3495f97c6156c4af4e7d87d216f273cc2f3046a3ffa394cee90f82192c3944e778c92463a729c055014139261c586ae9c6b440484a4e2786b63172712c595182d388e33a85a90cb5385e32a86511c2d387e70f88e30aa2299270fc54b0aae238270ece1d1686153c5ac4e1d8a9615545a04e1784b217ca66ec1e319b9385677386789c0f2f642a78bac9bff2aec2a58abc9bfb273c2a589d09be7089c1514bd597aa152c2a8894097ab2f542ab893e8d5f1abc33d484f909e448a6f6c4d917a537ae2a68b9897f3134c5fc49538ab6254a5dbc54d0ab22eda521c54d0ab2290a4a9c54d0aa6254a6f2c3092361376607280a09baf343c27f8d148757007c7c3418383060eac2a28dd58ca21a5a47bc55311ed373e3be87be9b8b077c84c4dc38612199c3264dbd849e107472d4d379a6e2f7a6d9c50d0a322e226a9cd531dc136c633586929b5f08d46d5c309063936961f3914097f7143428b8bfa9b4712c40694d9d8ca2151249ac9351b3a24bc2aa89409b3b155c2ae8ba8926b15642a9855b1269366602b80a29b2f2cfc2ae890e9b2b) (ReplayFast.packedGroup 6 0x3f2c64152a586060ae2951c03300620c62482d2a3120a154c48052a38aae156c58752a1806213842dcc5490b72150a891cb490aae243a70ace15224525864a4855312c14a7e2ab855312854a7694d85510a9a240294dc9030ab62c3294cc08b011a404208bc30d022e0c7a94bc2a91ecd4a5629f8f06825f03e409750fd8cc643f2949ca6f045625e24f7c22f044e27ba948c64b063949563ac87749f9f3f3c90f4789891e03a492a45b18f1216c2947c6c3105d4a362bf84cca51703a4249907ea5131b0c04a5287838a47ca41dc66310753f6e0248fdaa50b19d41aa4369861609ec1b452838b4a187282dd121219e3142333c66720b54a067378df106523ac293fcf8523c949f62d286330c3931fe0818c7ea207440c8fa527b85e645028aec27b22b9442e1db8625221549e611a87289feb007c7fa527785be0cdc8a45275845e1ca2939c63318a131867958c611b61433e25b90cea4e312dc2579072a2eb19c431985ea96d326b45b4827b15e1328e71c9175194538e671c826b04d2391a71cce3904da397a65ac26719693aa66d890271e55267607c81b91d51038e02680e292db2674117896ca4db449428c8e149bf3198c33d4d27a4da37e4693526f8206041c2a2526d833a349a692c19d032634921f5c47507d5473632891cca4d718fc25b8696a4d30b7414b52678cce093c1965265894e10c280dcedd071a1ad27a0ce4d1d2e099c7374dfba4121a5a699c0f30b1934a66948199032634ca694cd29033a37ea6b9cd731a1d34c66988d02900b201441b4d7fa00235e6010807a9ae736140ca8d789a6335cc0ca8d7e9a4f34c40c98d269bf306646fc4a7b844e08ac53d41ed81b20674417901b03d90cf6131825f067a3d026f1cde318ae10ec6f052638072024a930c0ff0259497e07f8176a4bb086c147525b83aa0de482a52598a26198433c8f3d1d3d495e10a85dd04bd495625284caa4a7175c32d5251865204c2927c447085549361e984990841492e01c8078a49302ec06784caa48f12947505245861e0d9a2dcc1d7030d090e2dc8242a38f00cc01891c6a48701442de8240a48316742fa85bea47f085416c825ca47b03b47c6523b895a0f84219435388b60d4a91cc3db1e2148de25186308663019c0348330a46b11e42a452338ae2151273bc2e104c515be2b784a50a851ca639486471ced1ca6394867a9eeb0c2c7ba424380be090a918c25904750fa632a85450a920fa4788522f895e11f2916c56502ee1bbc3c0522b84663df2674cce90c1548a629c8e00a44f172c75d4f59839602240798f58a44b072c0c35041879e012c35250318bc64102771c03b01f6064c06e81771dc601e210bc217086640c4019833d04c1488e0e384f923e53c5624f8f14a44303bc03681dd1ed1487e24c83d3083d4876223900ca38303ec0db8176a07710f4243903aa2fb16040de8c84a183042463f46db80761b6a7f1c1c71fc53f6e1e6843709e20fda7a7c46101de16148eb4eaf81d2129424780a3004211f26dcc59f0c392f563308dc0915308bc8c848a78b4a425a451c11b1109228633e87c90e9a45a2446c61708fd1f7e2a985570fbd216608d90fe90930c2c1b348398aa60c92414d0c10cf5205673387fb89fe39b22f6c30b0c990cb6187838d065913f6039807100de19d4649865706a90c9627e88150006216442588a90ff617b42fb88a1045e0c94453859321da3f6c3c886630e5e20a47be8dbf10710c9627e863306491fee33884fc8bdb212c454881509fa01cc03885ef22ca163c450822f049a11122e4c59d00e601c48e044fd89fa22a4451800310b2205481688a10b2208bc62d87910e5e3df441c8dbf1b5620a227ec8a3064a189432f867b0f8e1ac427e8f4f109113f6451865f0cf61f0479d881509fa478c1c187fa864b488c5ea85ed1146197c33d87c10f8e1efc3c3873118a220a48be8db9064a0cb418784fd86fa20e2192cbd518a220a44468383019202e4039807100de0bfc3fd82f11cb637442e484fd064a1ee26dccc5122fa228c06480250b9e163c2ca88a70c3a0df41c1828e8bdb000c42c807100e617b42fb88a117aa46bc628858f1052198c6dc4bd580e201cc7578d35114217b400188590bf222a4126921d17aa20a2757c84905ee02e4064830311463abc910884b1152180c32f867b0f8e1ac4126921ea4434884911c84b1151488605c80c9060601c442482f700e6396c0378dd1244213ec44652219f56212290fc2f71d5e01cc90f845f1d45487e2e586429d5f01cc0388eaf1d4a172c72f521d90920bdc05c80c9060616bc33b807106464874453921f22fa17fc72f521f80e601c42d291aea43b198c2c98db99fb620525eac07300e201bc33a8bd50be6195c1aa838b0cfe1f24628874d1f0621225eac633114e164c6dc844484130104104409f813e12524a9c95317a91a760ee869c8087036c0214c3d81b230f290dc66f06b63602118c06704613cd60db8f34a0e306ec83851ad80ce46b2630c66d18c1486627883faa09306e48f94ce199c23dfa56ac05d20912a76335869305c6327a47dca9d11f62b9456a8c9ea42b19c431e869491f723ec9094acb85ee43e254ec8fb153a0e2c4c9c2f7214e0eda47dc8fb06ba2b9456586610cf61f1c358864505e20e0c4c948fba42a0e1447d52178aea163290ad20d15ca)))) (q (q (q (ReplayFast.packedGroup 6 0x82c1b1923d0506182468884b9016a1b9c0bc852f0e161a6a25cc031004600a403b8497094211fc68784b9200148f604080c101ee1c647b786e70d9e05e4250849d0a5e343c7908d109f8b0a5c1bf8290859b4b54017825c81830b3415d802f04ba0b347e28d19059e03027e2c2cd057600bc979825e859b008c68182cd1a3201dc2558fc49c4711448004e178626385c7115143859a13fc2e59142a443128424e8d0f1a2202343d04ef19a0e0b8468b85dd21c64bf21d5c14719fd01ee23180f500ee01b497791e91a3201ec01083ab1a063bc48008d0e9de34b5c67f8d791a2a06f484e8cfb09fe3bc21d5c0f508c648f41d583571a1147a616b8f789f2f0f3425084370b8e10843b086bf007e434467f8f971a063f7c8abd2cd1a0d3e5e01f83cd094210dc2e384210ec21afc7cb8d0701be01e27cbc437007e43447cb8cfea1a3037403c4fdfa5ae306c68182691a12340415890d08c6318243184f03859247a26bcd2cb1a2e03bc2548d791a1e4b5c67f806d00ee3c0c68392ef01a63efc81382d71a06342c68c81bb213a33ec27d8ef09e073bd47ae80ef095235e4687806d00ee34341e684371e06344404680d31a12495c96b8cff01c234040a58cfb037213ec7ef84a11a320b841338d029fbf46b420f4f039af2343c686843724ae4b5c67f80e1010a1264684814b19f606e427d92b89af3402c0778d788ff31aac610400580f20014210407780ee345a2f4d09d1835086605d80cd0f75085e24f85e91a1d01de03b8d030432306c7ae8d01019a099c10b45e98946126c68c8d1107c2106210cc0771a06033413582179a0e1fe4684420784360a5a0dac5a50c2e17aa063c0e101be33fc96b8c1a81834b446854077818233ec84e80768183031c060807682731bac3b08424818f033412e801f017601dc03d8453019a098c97980cd04ba007c05d807700f6086413184630ce217a2060c0c11a2e17742f18d191a1e128419192d719fe033423182071a164c0c0708d091fbe341a060c0bb019a097c00f8f0280ef033460d807721c6098c680826d25b6341c67d9157208501de68b8c1b00ca06d405d80cd0b8e17742f185e11a32343c250807719f607640e981cd1a1633f467f82cf0102037483586cf1a1a3dbc060825d247e0804682827d05320bc417f8d068183031c060825925b60d0c09c90ab1a0101de68b85dd1a32178c68784a11836488403b8d1503ba074410b5221983602ec066825d041a34041368d070606455e60d8d0904da341c1e383c1042f085c67f40779a1e13fc68c85c7036a0c8c09886eb0ec2455c2138077001e004c11882cf05924884685456b89ee15ac78a53078ede1d7a982c44f1e25455e27f8424a067117c7db42179836033410b832318be3424680826d0ff2341a10bcd171836037468580cf22ae34041368d071a1240cc68c93031a1e178c10b503381760334819838306054c0e0da82cf09424c0427f8d1503ae33f4858808104614c068d68cb101064bfe0078d05084e171c87351579a2e306c06e80cd041a455c8718d0f0b8e177468c84a120d642b468652fd84da340297dc32304b94b4e07a8d06a593076409d5221a5a63412103c2df01de4b5c67f81b925de3bd403d92211a1a007c68a83cd04be13fc2e38207026143962e382d91a0a0b4c68382e11a32019c15d80d1017a439497287791ec218c43048d171a22178c6878425084e10d41e692c909953ff61b181788e0f07140338329001a3d8c7b887070022094a006c00b001a3ff297cc2bb05a60b546818d0b04160ca48a1c2530e12450a97bc3b50eca1be436a874106460cec1ca8ff119f60d8467e82311a3603dc97452f5837206ec67d83451a154bce2ee8d16a5e3344491d8d0ea4a3114468b4ef19dea3434077807b1fb23bc46808d0f04ce17646848d070ebe413478c92511a153bc60108ef0a5df006c05b8f039e06345a076c06d01da034a976c43b0b0a344a975c36125d306440c352e783760b043b252e581060b1c7b152e3829e34227e2c2bf058a341c7e28d04a5c30cec96fc26b1a054b761f08ef0a5b709a4684833b1a0542ae1ef90aaa5b31a4468c525785760af415f82c31a0a340c92b8d18a5af057468452d5867634221d5c3ab00f54b4e91f92d1866e3422967cf5d1a2d4b36133826b1a2e34047ae8c1aa597344c0b18d08a48f123492352c9891a3432963c14b029e306c21d8d12a13b052c68445d98b960f3425084268ba717642e94d7588961062693cce3213a3a7a690cd271ae9346e06e81e68537346c14f829b1a41346e68d829d1b994b160dc84fb026145fe041917ea587017c209479b81ae1e6a960c055024d4afe02e8126a57b12d421952bb8a1a2e2a95cc6a7235a4ade009841ea56b3934737826919b14ace2948682a56307c42c652af82c6328a956ca07131a08d456c4e2b887238aa955c10f030d3ca64da855b1185223e076887d80a601ea43cc55b0aba2eb2409c4470b79203e409880e90ef21dc2868517111d21de43b851110f9204e286881290d73b847948edc90d321ac43c854f10d145fe1638230a1f714ac3f64df5853e0a746c64623811a022c3114d7d84f6406a6b8d0fb1ae134b66968df5033235f2062c0c5080a4812697c1991a5d35ce1ad917e9a5734ac6b952a9818603043f083b0a54f06540f44fcb8f66) (ReplayFast.packedGroup 6 0xd3a166c56d1a1e03dc0028cfb03c23f8c37587610dc2003468181c709fe019c06082cd1ee24b9497f42cd80d233f408880c71a0e0b4c19e85c705f107860068d03059a341c0638323000a33ec0e3856d1a1e13fc017826121ca0972006c00519f6003419483bd1a1500369668d070ada343c0f08d190b960eac0028cfb038e13fc06080f705f200347b843bd877a33fc9668d070ada343c0f08d190b960eac0348cfd000a33ec06080f7064634241e090a11a0a020c1e380dd115a306a1e3c1c709fe1a9a1ded2cd1a0e15b468781e11a32172c1de83ab8ada343c0028cfb01ee0b4416a8d051a160ca41d58fe2877b001467d83bd05f20ca425a8d0a877b15b468781e11a32172c9668d07000a33ec27f80c10e0e342c68483c11f1d07869668d07000a33ec0e3856d1a1e13fc06080f705ae0784353817980d233f4018802f0106021468281791a21061630b926882f312c430b8297030a120a034c56d1a1e001467d80c1010205e468380c700d2345424f919480d301a468583bd25b1044e0b18c1a80d305e468381131a06001467d832900d105e61de8d19004600a403b82d702f203d40694179877a12ac68c406980d2031c0898d030c62008c0148077092e034c07787a480d3031c1de8d190226340c0028cfb037e15b468780f70062034417182dd1a163414194836300d218c40bc84990a5e344431c8482877b044c681800519f60f1c1de8d07018e12e42f08c1b0652175468543bd878e03442b68d0f0226340c2e5800519f606fc07b807705a20b546828d0b04164be41b18329228613ec3db8d151a261c1437783bd02f10f1e2b68d0f0226340c2e5800519f603dc011802900ee0f1c34580d5018e0be40698d07065212a42528d0b1a12345468883c11ef63f2a345c1131a06455c0028cfb0226340c2f08d090652412c68545e18ada1a2c68743c78ada343c25081131a06172c0028cfb037e020406080f7064608c417cc56d1a1e001467d80f7004600a403b80d501a612a42528d150f323442089c02f02260f1c06382f91a0d0f1e08983c7005e09f431845d7895216142be43c78ada343c011802900ee125c250849f1a3234541708fb101a603bc7788c1a822700bc08982df25a20972089c00502e2044c0178d170bae031c6838f8705a601ec8218315069e306c1e380dd19fd175e2e38d0b1a2e175c2ee85e10ada343c68c868b894218c60028cfb010206fc2f4c0f7018208c22f0c56d1a1e3464250800519f606fc0408067018203dc018802f06460b3468380c704ba48fc36786d501a23414377877906c605e4297861d090618c468845d585aa36222e9c00519f6008c0148077204e03d46858fbf0652340a2b6c4a70062494478e43ab8e123082166c2d3005e4bea141cf7104fb0c8c13040698dea1d0438d820b065209f41778ff0800b00140348d1905ae341c1708d0304d617a2034c2cd000a042467e8081021a042c060856d1a0e0b4c14183ab213a306c68b80690baa343a034cd0300d2128436780dd1fbe33fa1d5c283000a15b468382d31a0601a40848cfd059a020406092cb0d9e42746848c1b01ba0eaa141c10919fa00142b68d0705aa342c1688d0506c60b4c681820b059a034406080f700623dbc377828302f2181c304852f090634422b6d2cd1a0600bc085810d1a2e342419d82610bc2494a25cc267259e3402166c00501a2042467e8023005206dc0e08cff1a164b5c07882df1b6e306a002c0051a160b3468192cd1a0e12d68268d08800b0b346818069021233f404080c101ee00bc0e0800503c212e437385d3092e12d425b84b10dae343c68a8d110eda14e464183d306c615b423845d3800a0434085868b0ba6345a345c4b90dce00140f0810919fa07041668d03021a042c07b8031005e1dbc7bc868b1a22437c7e2870b1a0a14bc7fe468b806200147bc81e1021233f40e082cd1a06042c086876f09721b9c07b802f0d163f1468283630a6a05e2345c0690c0e1a2c32d86150e293de600281e1021233f404080c103820b3468180690062042c086876f0dae1db425c86e701ee00bc68a91591a2214e464183631a0a3f14303847107a63de28acccfd21be151424150df80d2181c30b87158e2a34123b7c76f1a2a127c7bcd2bd1a1d1dbe95e8d0f0ede126468844b98062042c0868005021233f40e0808101820b34681806903c202d4014802300ee125c06984b91a2a3ec40778d070f4b09ac60d476f8c7e1dae30985e58d16196a25cc49f1a1e1794928915883c3008c014807701aa3de2002c10919fa07041668d03018203dc0118029005e01dc68c800501aa034c25384a9094a343c68a8d110b9614e425c84f71a2607843d2876b246e1ef42b6c6071f8a34120f0c4a91a2a12946888539015a1b9c3b781770ad207840a48cfe8973437c983856c800b346425c810919fa020406081c1059a340c03492cb0daa1de401880051a2a48f42e58d0f1c46345a91ec0c1246e181c91e4005a59600c480a8d0f1a120b3468185cb00d2042467e8081018207047b186bb1ec2052c963800518354b2e250849d25e112e633884b8a47b042467e81c1059a340c034802f1f8a34141058363247a09f468482990296306c13490851a0112e668c810919fa07041c582cd1a0601a4040810d0216030407b8031005e196c2d28fc51a0a)) (q (ReplayFast.packedGroup 6 0x85c67d81c5001e035401b8c1b00ca000403b80f301ea33fc6838fef076a41c467e92eb1a35095e10690aa8493455c118c0f5001d085e971800100ee04ec0078037183603cc07a816f25c2341a0bcc5110a2e2d12065c4351e2500ae252825e801f085c015800e818f16240f0402b9a2e00ac7e48d0e805700dc60d80c7042e00ac61992fc805700dc60d80c701960b8468c82d91a0a0b7c6858217005633fc1368d011a1205840bc40c781960b8468c82d91a0a020c16f8d0b0576034410b82570462344412f8d0d079a031a118cd191a0a020c1e980c78b8e12840638037183601941368d011a1242b468684391f2e10846898f61029e3d8c0e28cfa819701c410b80c7006e306c03280771eb6344404282311a1e12641e9826d1a2e00146808d091a32438c3798c5f06760b0c2e38d0b19f607147b18f6108421ecc21a843b1a2a344c97680ca846301c403b84a701a600b468b85e308a210ba10bcd07042e0924118425f88ae219a124c037183609a417e82b11a0108c67c68d02842f0f0c6844037806e345a0bec2c31ec501ee1188186806f00dc03d8d06806f00dc23180ef1afd00de92b80c7000a3464231909d19f64b5c67f8d791a2a128c0dc8d0f200613fc00f8053235a34342ec83cd1a06109c2e3827d260100ae68480371a0e0b4c163808325ea0374191807100ee0cec67d802b196245fc85880891fba1e846eb402b81ea0b4c03b849724423efc0158d18806f0b1c04192f501ba0c8c0388065000201dc1368d091a2e340497b820d092e05f401b8079042e343402f8248806f125c0388001006e00fc68682499a9240c468884991a1d05f61da86b702fa1cf4118c3610729085e21a8439042e343c68a85e3202505f600080770d6e1af439e86ff1fe2346c9748cfc82f3128416180c702f23414041800f1a2610ec3798c331a160cec67d84fb038a4ae20bcd0e7001d03062cf85c2800b05e40778c1b018200120bcc0c11a0e345c2558077001e0b842ee912c826703cc255903282270f646ba40c185ae03d43dd4069837a436a014c0f523d1003660d800d0052341c7288d08801b00ac03b800d05ae3ec2015c0010056006c016808d1a22345c24c8d0f0bb61144216402980e24b7a006cc1b000b341c1358ef11a050006018856d1a1e01a467e810f0222000424b84a1093e126468c8d151a2214fc3b584828003003468a800500d233f401180011fba341a000c001001f4b346814005801e0004681856d1a1e001467d80c1022600a468c85cb0e0e05e4685411381a2003c0008d03001a34542b68d0f000a33ec07b80a9018e341c2e982d705a204cc68c8d050dd2172c3fc4029801e0004681800519f6030407b82e305ba342c68281c506523f4a007c0011a06003468a856d1a1e001467d807709f6344c01480c7001e341c06885850ba60b5c168857d1a3234142e58c21234a0992014c56d1a1e001467d84fb1a26003468a806919fa008c01481130372071467f8d0b20f6161c05e80d11e0e0e840be8c8c8227000468182311a16044c0bcc2d522ad044e0898179059a3462089c00519f60004681825f1a120c8c1188d0b0ada343c27d8d1300d233f403380c100ee1b3c7b782490226341c1e090a1076234141b08f9d05320bf2089c26b0225097e14182f91a3205e412f4231800a33ec0008d03018203dc194828305f234640bc823085f3001467d80c101ee08c4166c56d1a1e000468185cb0c4a003468a806919fa00c4041808500fa341468884af0a7e120c30c91ae85070004681800d1a2a01a467e856d1a1e00c4068825f010602146828d1105ba14fc2418d190c32172c8d7807c84bf00142f48cfa8003003468a856d1a1e001467d8067018201dc00080d105b20b7c16982e11a0a342c6838d190106071406386d70eda09941418cff04be13ec2be85871a25097e12f800519f600041698d07018e0b7c68581c521c90a0e000800d1a2a0b6468282e11a32020c06082d31a0e031c0028cfb00ce0b7c68581c50dae1db413287650df2034403b828284bf003468a800105b234141708d19010603041698d07018e001467d806705be342c0e286d70eda09943b286f901a201dc12f8cff05070ed40e286d30af909960348cfd0ada343c297853f0f7a344212fc00105b2341404180c105a6341c063800519f6019c16f8d0b038a1b5c3b682e11a3203440068d1500d233f42b68d0f04be13ec689858703c23c1c688852f0f79097e00082d31a0e031c0028cfb05be342c0e282d91a0a020c06080f7005e0a0a0f0c4af252900060068d15001e01a467e856d1a1e001467d80c101ee008c014802f00ee41ec2548cff01a606e40778c1b000213ec68985850afa14fc68880850da100060068d1500d233f42b68d0f000a33ec06080f70d4e000404284391a22343429f8ef2801f008c014807701aa3da2006c02f001a340c0f082df25f6003468181e105be001467d81c70ada343c27f806919fa044408780c101ee00bc7f186eb0ec2097c7b88083010a003c6828d11084e0de42e38ca504ca18641a3865a84bf00bc12f41e1801a340c0178d0b03c20b340638d0705a6097e17c85c704bd0b3668582cd0ada343c07b800519f607847f186eb0ec21b840068d03038e13fc0348cfd021e019c060802f1ee24b940078d05084e0b642e382650ce6) (ReplayFast.packedGroup 6 0x375c49689511292134c474837f12120c2c0c0896507e616c42c88967070e372c49d858f0b2625a431991a083030e1c1c1891d1b9624ec3f487eb0f56163c0c089690b2a259c17b90a71bb70edc1c585710ba9060665d838706fe31ec0f08287050a00d48b984e3030248d23d5c38712a225241c1891d09a623a41bf8909061619343d592109baf0e1c0be83871b9612fc49d4dcb870e15644a44dc5845e0ab26dbc6730ae21a5a6d1c3ad242936261f285f29b0f30c420286029af3036c3534d75871a3ccc9334d3983ae062a68fc6630dc903ae0758fd89a37197c33d4d198bee46a268bc405018134561af81689a2712c423e4d11839e174a687c38d1075343604382b89a0b0064011806d1a09342e9008f509a1311444094d039a061bf2683c67706bd3416093816a9a071b845394d019e4a4afa67fc0d9012d33f67988b0099f70e3492248e38aa6238a48ad1230ab6154c48a43158cae0c547a84cdb8b8603041f44907920e10fa66bc5c3089616fa65ac2cb058e3952658d1330a8532962cf85bf22323c8a103c6530cb2081a641c10b259129e60db8a78990306dc77144b9807e12e263ec1b9026131ee23a92a0987309b465a4a818caa2a02616c499232d20a607a8828983715fc0fe4bf181ea40d2121c5a522e9084e109824297cb035c9254bb389ee3c52559c1932381063e0e9818e87af083c1eb4a8189c2479a364c2bd0d91060e2bd818281cb111c7fc406381ca018a141c53f050529f602d8f3694f303649534a73837e4982535c29d24c5219e252886694c70b7430b909094af19446164a3b85be098a504c66d19ca458c8d482e118bd10fe21f906914e5087e12c821e887f282421f4a2da43604ea281c5030cf128262b8919f14d52066861867a8ccf1644333443f903210fc2948a80887f2064283843f141219cc349862514c61984516443f903210fc31286630a0e28b661c867893c70e349228193198910fe33b88190a0e1a4c894864f14c629f489387c70ec6149c51d8a57087e0fb41f98a791037180c2de48198b1a20640fd8a2c9033278c2c68d331032206c5d98ab31b622a02559c81b103234cc2c68bb30d26197466d8ab2976712ac03b4ab39b8a16324f1cc9f0d2e1a64540865d0c4a14524b0c5711b6122b669984ca91173bd40b34889846a4642426c47508061252414c4ab099d1fe62bd85470a860754328869a8fa318cc83947bd85720dfc93447bb81063dda3dbc58b0fa11a2e02e841085371a2c14d8d1e8f6739541b18e628ef30bdc74b47778d6239fa287c5530ef21ddc28789b50bf617e44e989d50b2219143d6878b18b625ca3d2c557118d1de68b787a513b11dde3bb87790a2e1e9628489e28f330c3c3dc47798a12141c17b917713491dde28382f7134645dc8b789d88a2b20a4320450f8a2a143c4e6476f846a1dae3c58f3b252216ca38ac1e10caa48d2385c511108d1c2622f84c68e0f06e40f442ad8616335a03dc59f03c2030488d8057055a01ea36dc5dd1ced1b5633885750c761a4a369c4050b891b460c3818d03ae150a002c49d00091a2e047829b1b960a846ed43e587ca3c72318c2df205517a607280a68bc314743ba87770eb21bf420f80b1015a07a22ecc49f0b0213dc20f92550a39175633886968ba73db434b45738eb61ae420f80ad00f115b6252847c8acb126c2c08564897310f48be8f7321a112d607d86da8903126c85f442d84f63ae20c4c1030311108602a8d86878f015405143c38ae647aa180c033051e0a5416e830087830f041e18c8104d238421e1c26d04ce31f21e0ce0f18f609ac70643bd808a03640ca90bb02ed0e561bc884c86cf299c4bb8c4914d10be633d82f71f3507f60fe86610cc6192432e8695158e0e2c1d3839f16322d4c17c8bf305ee0edc3a3873706ca0d9c13a8db917ee09ec4ed83871296065c0cd8ce114b50be6330927514b507f633082f9068e2fc48b5863d03fa1984444888b170e0e541d78ee4872b197434b85770cc222244458ee483fb19845fb83950c7618f43308663158e22244458b53073e44842bb80d306ae07f407a83c8872b10d43128661072a2c641de91ab0cfd0ef63e386b10c860bcc1bf89da87573f4432143958c7a189433086630cba191c32087ad0f3a183413d83ab158e222444589db075e0e521d5c6970aee222444589db072b45cc1c38bb30aba252a1a3c6610cbe2fd219ec55b12490be6330865f0c662fd216cc08d00e20b846d142d3894a123c24042cd811a12bc866428383ae34e213ec31123fd09961c2837d030d095e038825684bf3fa418e42498c4a36e2118c0ff1f65085e55985591579078623c862082fb25842ad855717c901ee07480a080ef0b8c869403781c205f2007c1d523f900161e790bc800300041188d070586001468c400d86be1a040b3400180020034688800f1a1e4944789400d806e127424d800c801f00dc250849f001b34640068d14800300041248d0325a2003c01b8c1b1e8a340413692d28003003c9698001006e306c136826b00ee34041068d0280ef003c05e8037183609ac12e8d0280030004685400b8b0e0782000c00f25a6097c0408cfd00160c8c10b8cfb038a003c01b8c1b000201dc0798cff076a04ac7ca86e903221d0403d425f8646085c67d81c5001e035401b8c1b00ca1d947b186f90dc2))) (q (q (ReplayFast.packedGroup 6 0x3d2a038c52f02ed01b61c68e3b1db9009645281b28007009400c824d05ce000c120807306b6032405c807100da0c0c2ff8ca280070b9c339883f05ee000c194c72d1e761ac43a3806f876e0e2c73f8694800701bc001824d05ce0d6c40e830b1b7e20f2001c003049a0b9c1ad806f103a0c7c74f87ff1146375a037c00309fa01cc173883f00e201bc03686d3102e0bdc194870b0f821f243a69169076e077c1c583550cae3cec18f8803022a116c0b34803863a08842e1470b8cf6198444946d3907e197c56545c98cbe209a27ec4fd0b92088438545c9849a0b9c1ad8003110a1b4c2e4470b849a0b9c1ad84fd110a01cc45b881d0e16163c44c866509a636fc7ba883c8e170b9c27e824d06b6000c44285bd080a17262ac887289fb0b9c038806f09fa0e2c1aa83070cae17242df8221063a1cbc3e48d1b00e6032405c807100da220444986610a1a19f43e08f3b063a0c0c1108ca28b93000c173807100de13f41c58355060e01cc40b880d1022134c004843f206e10142ac880a89fb20fc03984fd102e346c3e4874d10060eda27ec83f05ee20fc1db87471e7620fc17380c9017201c403683031992397c1948269063901ce00182e70cea01cc2fb916480e70934173807306b620fc27e88b105ee1abc330889089fb20fc17b824d05ce01cc1ad883f09fa207411783b70ed61d1a27ec83f00e649d48ce881080e720fc17b807105ce19d4039806f07164a1432b85f30c4a09341ad84fd103a172440844fd80e20b9c33a807300de0e2c94286570be61894126800309fa17dc1ad8f7b0e1622ec93a88ae8e17190c3d6878b19ce22c444885c98cc22062001c24d05ce0d6c001883f00e601c46a288070b9208bc42d870b0cea16742f982f70c4a46d440c470b849a0b9c1ad8d45100e17243018003045e216c110883f00e201bc0368c390b7e46a432b864f10c20d5432f8e488b930934173880706b6351400185c90e16218468d87c11e763df46df88308e17000c33a916524ea216a2e4c83f049a0b9c403835b1a8a000c30182f70cea0ca418e872f0f9246d433d432980e201bc1838649230d0b9e385800305ce218c0018823065219ac959884a8653201c001883f0032009442a8329044209046d585c90e5a218438882f71db10ca61268681000620fc06480b900e601c4037830305ee0ca4117885b0b922084430432980e201bc6e68fff065238c2413c62710311c2e1268d07104e1c2c8168884904f457c413482d8612347a415c30920b1209e17388030e16032405c8071101a22148168f85060621fc8c291808e17200c413870b049a032405c807300e201bc181835f0a56212c8c684bf105620b41278dd109f6396a416c55910dd20ae038806d003200946638e5d04d239148bc8eaa904f0b9c41580c90172226418187ed102201c400c80250bf217ec413889104824602415c52b1131209605480789043093c6e88e5b09f63972401c2f7107d1c2e385835f04991c2e8b3918d105a200c41f8821205a20ac1178591228216ca173cd07049b20e441f887110a60c9443a870b0f823cec330824d00de01b41738165022a20346e090ff106a36fc41242e783be203419288750e161f243a6824d00e201b41dd82e71a0a20946a98221193121c641c887090a7214c2938c3e9a0b01c4037834b071644da61fc06f00da3e3241cc853187e01bc036816d1a0a07d441c4f8d9f2605b261fc527107121c67c6888490a7214c61f81151f1a3514001806f00da008c00c8807024e05b4283885517aa0e04418485380de01c47c7834b0716077c41f8f8d1a8a000c42a885310e13e3e0ef8f8d1a8a000c41f882310a6201c77087c90e9a354c1dd822105ce3e3a7c9c1f51a09214e42985190a2621d2429c8550a1a214a7c7c07100da32627c6cf010a52212a7c3c6270c8120fe41f91709f0b19ac2fc91c49ef701cc0388f798b4a210631991ae907f20fc25f88409087468432a87d8908321042ac88429eef19a45c845ef8c0a17ba103c2db040d3dc67d183b68efb41943be86428b4718a4320420d8b4608342df4d71a2de277428689d09a5b145c4b949ef93de4a4a691cd231ae132e60448cb89a4734b40ce81931a453db66ad819d1c513da68d4841096ef15645bb4f078ab22dc2028c0511e0e3502098c4fb026114ee32d83e78a7612bc1f34139827204b2212c4a108493c1e1068f07186647b48ea914e9e0f118c7834f5189e217627a2c4d9168d3cde278804907f53cce02483cd24313c8e32d8f1589c6138401a4f079dea083402882410b3a490a095c1b902553bc67c987a69dc724cc4974e5180ce01ac6f04131894204e40984e2f80260fea70cce2f1c5a172c70c4107820e307a71ac69724161632708cc1f257e170a706c0bb017a15c41958698858b082c162827e99df33bc67c45ad8b5a0a1c30e488d89622232631c08b18c537d627c8a7286ef07541bb92aa9bb7449c8468eb89b97146428b89ba9b8f06f40e38dc692d315742ac892092cb048c0d949518a2614644e6441380a6104a49dcdf50001247604182bd1ec524266168fc1243d1fae7c2827285130a246dc47e9845e1eae71a918883031eac1c38951030219944b3865d070624744a482f70a9a25642b88ddb0d261ddc3a547ab870e05f20c0c38702fa0e1c4a481810b6315344ac4181870e) (ReplayFast.packedGroup 6 0x224449049618ab615445bd46358c6a455425690728adf15bc839492d84360a523e6c38b0f9924ae2bb92b0925309ec21f4927a4d61a5243ac8750d2523b647685571549247e4768551154523f633886330d351ea60cc87a891770e7c9548854916f15dc31f8698916347dc39988af8aee1a5a156c23505591e0e13d86271d721e0c7a548ad8cd621d46d848a388f21f42007c5d3001e1a5a44cd2a307c9224e32a86591b1118a631282f71031006600c837d0c512246496850d1245039e07380a68007000c6314885800632e2440c0031e4521fe0018f1490eb000c71a4873800629f2438c0031a150c56001831490df000c90542cd80060b32432c0031eb5218e00190aa8053000c0144077800601da430c0032391183e001860e90bf000c82d485d800637ea42dc0031d512156001920890a7000c7ac484b8006433a41fc0031a9120f60019172906b000c8ec483380064452418c00322391d76001875c9047000c85b40f1800603c20f7c00303dd2086001907a903b000c81247df8006409a069c00301a51e5e0018ee4806b000c01a47398f3a1e52314c6290f2e2df439c88328f2f18a45bf87391242208433585290aa21f6c5bd46298f2e00641c086288f2f1ce440e87390f2e00641bf855b067a3ca446c85710fbe0bcc64f8d5f07163ffc476479780321e5c39c837f0ab63ca4496927911b1202e2b887d88f2f1ce42ad89288e730e0400c45f38ae248cc8db85468adf3c4c2f943b98ab6202a1d5c8950cad00663cb801907721ce41d5882316fa0e1441943ab8e722dfc1dc83ab0f2e15bc5be88311067155c4904831965e0e1c4da82f310622e0c5198235220520c61c389b508f21f445c08a330b2208d42d9878b104f1eb476f47398f2e00641dc8739104620741c28738904743cc41a47398ade1ce440ec55b0aa6249a39cc56f0e72154c59a47398ade00641c388310aa626ec179873907163cac3128f4b14721dbc3d64739876e1d1c3b78a388c53156c485456f80321e5c2afc66b0a521f6a273d0550a8d0ee600c879716e614a42b7401987561e5c411883d00322e141dc855f0ae2139a2afcb8509ce000c8908aad061e219426188391742164425d92091bf60e0c34c86511382189491987d902e243bc5d143b9970a0ee4273c55317390ee65c283b90ab624b21dcc0030ae22e144328833167a2ab41c683871382139c5d183b909a62e42273c57108f2184c3ec854703c2194485086968773164c13d87388033208c00c881d0aa649d451c40198006208c3cb883d0ae243cc00c84c309760ee46fd92090f5a1ebc328865d0d321e743e187d90a86189433c846723462f421dcc003098612ec3209209221100663cb8571107a0eac00c8b2f09ce0ee428387db0b1a19cc0ef8d0f153d139e3308b788773000c87985710afe121429786790f821f2439b874d057e20fc54f42bf861e33ec1c68fa11e6a0ee407f819702ee1bb42af40198f2e0eac2b880190a0e14343ed858d0ce6077c8d88d0f154100663cb83ab107a208c00c800321e615c432e86630cc2195c34b82e3104e2a8200cc55b0ae219e43e087c70d62212c273801910220c3c33c87c90e9a1efc39887c70d621f0439b857f167224ac42f807d1dba33ec1c68cc5065a09d40b88f35076e038415f87151fae0bcc32083870c5227ea425c00321e615c441fc6730cae1a5c171882689cf15c44088aa90b22139c3dc830b140115be2b8856e907b208c41e883e8adf1f6c45686510add20fe5b78b8512d228cc93c8387136920f64118b770ab6156448f8a3124f20e1c4d9482390462dfc2ad8385125120e600186710daa37ea411cb7f104620c62a98b9a9047000c1d5879710462dfc42e85710ab624a441888338ce61a5c1d6882690632e7c59b8aa7071a198c35782f3070e26f2411cb7f0ab22dd21d5c82315ea20cc3cb83ab0ab22bcc4188835800615c454e8c9f074645ca1d5c82315ea1e5c1d588318aa62bea1d5cae70ae2258464f86250716156c47e8387132a0bcc1d54827875e45ca1d5cae707560eda411cafd10462c02393c22f0b220c246e18726904749d45074817852e49a416d8694901b16949034797901a1e5c5bd83850aa224823cbc80d0f2e19ac45c854d21ba2e4a406c80d16f62bd45bf8b2f14660c2c2a88921070e26d411a8f7d0e5a08d48c88b8120f22e0c3198822901b1e5c40688170a9a2e545998a37137208d4179882723762a8a413c55324362e4a40bc387067b153419e4797904e205c6f54739861e0d9439c8f770f2d205e40b854d24ea28da413c82116fd208e39187851db616cc13a858f0c3920865c2881da4ea28ca273c4e909ce41f47739126902f15345ca4811a41e44a2406c54d15f1202e2ac891e900f0f742a1428d80060e0494c859f051a01ea401c7ad1e950dc623c81e124b6151a146c1e108120a341b88f228fff180c88c46138ae2195432785430c26195a3efc8d9046a24a23edc0030ae243cc71a86568e1728d42868a328da718cc45346578ae21a4a2e6c3a909fb18e434a424984ea0922192c63322510b9e2b8858c849b0e041c38994819315c459a40238b2a173200cc591224e1f043c5879909d241f2001c0191956000c2ad83850fb5006600c83250fbe0e1400140198a4e000c1c2800300460064093912e817309a46e840738c4e)) (q (ReplayFast.packedGroup 6 0x44a217aca29122e21645a540fd886a198c33d87c1109e0bd407e84f3144103f6331884f0cf61f043c590ed00961e7484785930f7e1cc4184822506621ee42d3890d179a03f426d848509a10bd66cd8cc685d701f448a4119a0ca246203ec9a907a2288c3318a1f236219e43e08387070201f479d854d144a3a044d3407d8cc619e43e386b10f823cec08c8ce700f9046627584d309bd01f633186790f7e1cc450683310f8e1ac43e087371e761ee400485990b3601f44d68af116d228ac87c85a324560d9487f811905d60bd41c986a0943f288c33186771a2a19ec08a87c10f8e3cec3c390ff0ab2287c6798a9ba0ca28aa511ca23144246c41c389a3044e354a511c6630cee288c68a43d1997226a454d811507a1347e8928a1c87a3198c33d87c11e760e1c87f83d11452134c2c98381141a1ee265cc9a919722a6e33b8d15070e0f4454d851300312a6e33183870cf21f043c58f3b153534560fa85271a2a428c0d984bf0b1a076c452801d027532e63318a23822a3acc51049a982f2198c33c87c11e76288c1c389a91d02289a511c55302f2198c33c87c10e6e3cec51081911b5643fc0238387070232e4575900521260e4c07d811f0a96269680486d88eaf41945a646df9d02288226fd0ff14450f4651189a521062d5a00bc6630cf61f0479d90ff21fa011c3df873106120cc43ce8593211e213c11286df0ab61ee408b855d0aa20f44352801709be1d5c28983f68dbf011c33d87c10f3a164c847884f044a1ee407e83d10dbe3ee2506c3091419267e6828e81133d34461178daa9a1f19fc3e4874d0f8e1ac417b85c90c860edc47c8bfb8c4a2fea685ca990aa62a4a683c19f22d134163318dab0d5e099c6d94cf985e22692673c5711021284650985591421331e46b855b144130e633186790f821e2c6734a9b953626ac7408a28953743b4541c22f045625ba4c0c981153630e45414cc58aa64ab25f1cbaf0aaa2f8a65ccaeb04f6268a506c30f141930e613d8dda92e33b843df866306122f3238dcdaf0a651aa661c89708a67012c84785930cc60c2487f82251bca0cc41e880fd0d521a9438d84df0a6214cc8d1908919f60b247ce4cb1975e153c5ed45d194062afc282d279130d0c9e26986630b2a002420e85d1064e14125bec19f1f3129ae06b8cb091770e7445d465381ae29aa1bbc65306ed16862d08b7c840f0dd41034c838682320a658c045207532ae0e1922c941317d45044565837a1592631c0e125cd15ae24f856a987f4abc7a04665810a410228dc51b23b9008e33280229873369c5084bfb87163ea24cfc38d133d146e8f08dcb0a3627424a6c94d0a2e36525f0c65111252f7e7678ed3087233e21bbc65906ee48ca5e6c593109e13a43264bc1927a15445e448f59782156c2a688f497832aec2a888f0974319ec56cc7c90e9a1f1c35882f322163d2a567cabf0aa62b62565cb0d0a962c3a561cdff0aa62b3a488d0d917bd169e5a2855b122110a67a28b4487ff344434b43699586280c4c38369150d0fae2d3842907fe13841f546118daa19c42b886110be605ec2e94ac98ab20e922f5ca710aa62952182c6710bd50ace15983048bd718f42f54abd8ce21f6a4aec95d15922af24aec5170a222ae2499c933159615742a88ba691e723c428688f2928b281c28b8a02927324e42a9855b12b924e65f08557128921e65d088791271236e5e088dd0ab2236a5e0c55b0aba28fa565c93315963b8a5dfc1fb02dd297628b8a5c897b12f42628855107215dc90a8796976f05bc080816c951b3df46d58a8c959314345644bb59a6234946978df697572edc5c9cbab0a9e2f5a5b0cb93157d2cd65b08553169524de49b8b34963b2fec69b49bd937a2c745df4bad9aba491c2324b35966a250a5d0c87912892abe56d85171581291678b8a4495232a4c2ac8a90842f2abc10b4add95ba154c5614aaf8aaa154c557490d9b2e156c2ac890c91d723ac2ad8a9291ef23dc55e855711e124de2ad8559126d23be4778aaf0aba23c2477c55b0ab223ba4add29f12b62f7a5cfca530a1a297a5c1c64f17050dde2b883770d2d2e76458817b0ae2174a5cdcabb0a9e2aba47bc55b11ed2e562898519179921ae13d886a972715345684b838caa15c4658865696ff15642a789ce93cb44d44f28dfc96fb100c2de4b779b72404431b847c96eb19cc1ab834c96e716748b183d91d09238e47188dd0aae294259bc673124e1a54170835486872cdc5e0855917c105ae19a834302d52dbe0f88164874b145c5da4137826e0e941a54b55961614445874b3d889a01448b1417982f22d542868b48929b25344a040eb82d603ac0b44b39979a15345f948af8ce60ebc45749398ab224e259bc5530aaa2eb211fc033004208fa59ac55d17552c762ac8bde960300cc1474afd82d205b40278d4095f70eb40694345866e0d140b54af38a9a154c58e4acb8a9e24fa556c4a707c9238e2ad88e29553049441a4aa783ba034a552cda313f512de89084b718a12a7e0fc807694fb156c2a68954947315dc3cb4a318a9a2c7a4fdc52712561e5a4e0c259192518ee31e863b01a526f62aa85531755256e94f855b12b526ce2ab8a38932b28cc2a68a3692d3068415343b9877225a45b748c3918615444dc49618e6236ca490d2bb16fd065e0cb883a867b0cf44b089209123) (ReplayFast.packedGroup 6 0x153c49846a1915e19cc35085710cae139c258847f0be61d5e01881868e3726642a689968dbf1b7c470854d11b91b7e2ad8551149d1a861d38db68c2319cc32b45d1921e15445a3438f94fa2f5c2a8894286d33e64177822712d1085e4578da31079005e00b9213002e085c4758369071e156c479895f117d0da600b821711d60da42ad88f31a1d0da65018ab911e2198433d87c10f923cec3a6837f150e341c7bf4217842e005c1b48387071e12141c084bf0ba22a544c48aa105e6146461745d18a9a15fc330850d0cf61f043e387c90e3e1ac43a685d10c22262c5028a8905e63e645ea827b0d5e0a940dd80268c2315c44088edf1f0e26422e8c98119ce2a5a1c7ca931572261c33082f30b9220643578bfb15810da610b8017152208cc1c383690ab2261417985c90c222ada1b4c017042e2a441198387130e0bcc2e48611158108ce5588b9a842f174410b80170cee08cc47b8adf0d4233cc55783870b920bcc1b2c9870aa62632119c0170cfe1f0479d88f7070208cc1b285530e350d965018f7d150d08ce00b88f70dbe0e04561852f032219fc3e087371e7608cc2a98a07044e2632119c9871526280c543836904660c2c7bf827b06ca03ec1c7471b940e3df4545470b9efa2a222e8c0170e161c6c56789450ba23314394471b8e16005c56785d10b263314222438f823e0e3c4d2470b802e1b7e1c388f68d432a6428b8a92842f005c10b404b977632c200bc6a1002e012c21f86630cf61f0479d87bf0e62267c74089ae8d43005c025843f0cc619ec3e08f3b07023a04350453397c6156429946a191a2156c4eb404b870e005c331843f06121a84372804b06fe241a350c387002e246c331843f06123e2c37245338aa62f0a26fcc73195103f62ad80fc89b725843df433186622cfc2aa8b488663154c2ac8b42864f244486c8c0480fb0e347c14017802e136c03e84df057e0cc419385118e1614642898a4c864f33cc19343318662143428c84bf1469137e03e84db11b60cc42868559148101f626d866300fa19ec3e4874d0f821cdc79d90ff0a2214cc26f84bf09de1a840cd819f19f61aa47cc837f12a23ca2354caf50a262c2a350c677127a144c44844df8cc619ec3e08f3b21fe1f243a6894d10b20bdc66e84de8a67144426d85070d42198c33d87c70d6214cc49946a18cc619ec3e08f3b129a157442c85a79b1e2ea2288c66300fa19ec3e08f3b21fe045426d8677070e169c68a85108b4f3a046b8451189de144468e43278cc619ec3df87710f8e1e1c2d384bf0ab6237c46c832711cd169e8328a548b4718947d4459b8cee180a299cabd1f0e21e2288c6630cf613a63e386b11dbd137e683894089b73eac03e44298aa615644e343d192e6154c4bc43918aaa2c0a025c6630cf61f0479d87bf0e6210a200bc07d0096005c5cf8663109e13b415f8a4d0a2628cc19884bf11b50cc6526851314660afc28381f50b1a12fc2b891ee857f2974526851114a1005e331867b0f823cec33b801721fe2c7408a81171a2a0afc42c894e857f198c33d87c11e7643fc3e4874d1a0e250a08bcb951241012e03e83d10b36012c08b88e50ab6294a08bc6630cf61f042c98e15022e156c274879909be0dfc46a411791b612142bf86630cf61f243a687c70d621f0439b88dd0aa20afc509837f12e601cc56c867114a9012e2bf804b0cc619ec3e08f3b21fe43f418487c90e9a045c198855b09d623340048ad90ce23d92198c94316fa274a08bc6630afe012c33d87c11e7643fc3df87310612045c2ad8a7d09d615c400489630baa0e2c6824117926e12142bf86630cf61f243a687c10e6e250c2a882bf06fe2c42025c6630cf61f0479d90ff21fa011c3df873106120cc43e4874d0f3a1cdc2c98e15211e012c841822512e237942ae81170aa2067c29984db057e44dc35183910e2e1da47ce912b229642222cdc59b0b4e294c1e8866300fa19ec3e386b1070e25ec2a68a6700e6168a2d3c59b07a201f42d38387070212fc331867b0f821cdc50886a910d615644b945a78cc60e1c1c0801924da25cc4358a128b370f44331807d0cf61f0479d90ff0322012c18487c70d620e1c2cd854d09d600241c085a313ce21ac58f45a399ce3b7c4fb459b8cc619ec3e386b11dbe274a1e8c3d111c60f444ad866319bd16668808a6e87a301f42cc838707020f422ccc19100fa012c331867b0f7e0e1c1c084dd061e21ac5e6897289bb284c2a98a168097198c8a38e15009619ec3e0879d211e164c3df87310e6e3cec18490ff044a37944b883310e36136c26e8fae89bf198c33d87c70d62134676f88bc87a30f444bd886b14310f46331867b0f7e1cc43e08f3b21fa0f44214c38d1a090f46740896c85d70e3467d8193107504664d988d881fb1534489407d81fa0bac03e86630cf61f043e38f3b0f0e046421484d10b4e0f4426f855b0dbd137e48588d706124962268c6630cf61f0479d87c70f0e0464268855b0aa228845a390ff033619c42b8837f0d2e1f3457544d18cee0d7c331867b0f823cec3e38787023210a48d8890f11ae153487f8d53122604541108d430ce215c41bf85d30d2e076477a8b6e885333cc486411982322a6c42c875687a325bc460885913450bd68cd842881fb01f4331867b0f821e2c79d82f501fa0f4468f8a2087a346c461c43938ae2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c33a8abd236246cc8d58ad90cf6198446082878a9e2e92094c04b01ce06d4094867f0f823cec1c08287148a3eac8fd91e312410a1e33f8675050e2d0456c8b7f11550a1e33f87c70d62339a094c129069606d2094c04b1a3230c40da86750b3a24c4319880d06220e9c25e8ee880970fd41c380e7009604a406082870a2904a6025812907d235c4143c53306860bc42e4412980960fd409483811ae2258c52283430bca478a094c59b0b3e039c17e8c3108b604a40258353050d166e478804b0cee2ffc1f4c67f0f8e1ac41f445158a660d0c48091fa809717140da804b0a0e22fc28a8625229e0eb443489fa8a2b25b432f85148097140c0da867f0f8e1ac42cd804a8bd3418434945c587ea0e1c0da850301ce166c2e2867f0f8e1ac4025c04b1f0e25b22e2cbd1236246cc17985c912d9166e3088db7075a4182281c0c1186219dc46244d38cc2197c44b434b869624d21fac935036a0fd41a544bd8c360f9c34d43f5926a030461881b511e2116c33987db12650f761b987f31939039e1c280e68793448425b8a510af9039e07389348253170c22e85be81cf06d41cf80e70c5206d409486a110d212f2094c629036a0fd4094434b8d4224ca094c8ef0369039e073867717fe0e0c0da839f11d623ba073c3850706039c49a40ed820a3842073c3dd079224f40da88af096e43a4076885f0c521a841be818b22421584628839f01ce19dc1ab91a91a861774680834b0252166c26985028b37348c61d826917690f761c183dc87eb19cc62882d724d50f7631483c9036a3ef44668c5087930e141c181b50c520f742ce837d0cea23741cf8c51224226241e485e92352170c2ee8f2524720d2c8e685b9029234ec435421f8626087a149c67507ea0a4c776892d01a2224a1f4c5331f0e0d0a1eec3dd0b3617121eec385126618a4792867706fa180c90185bf07ba00841f448ef83f60d5c1e44629870a24d41c19299036a0df41cf8c51115e36dc31486390f2d23761ab81b49083167c52a8840918b115c301481784ea36e2214c429102d22ae45589c2851f275c2a989f2836b06d44628016836b231433b81b5070e0d7c618894d018223f417e8f251dd63264029887d128202f41c0828e918b0e140dac8ef036a236c33183090cf61f0479d88c511ba157474f83831385237646281b50cc619ec3e08f3b07062372462c6630cf61f0479d88db061206d442c85591d3e0e0c46249818daa18cc33887d10cae45422f2cf3d1a350a1e7258cd504da3a4a087c47923420784143803510fe15243ec810f0bc923c62cd8c30836b005c4c08c31129a06d246ec8dd118e3a044784a05844e43f24c0c0171862030422b8677140a005a314c0c10b3e3bac79286290c722604147894094ab176c77b888292030bdc2e448fd9862030422e82fd19311e662ae89008c5336e4441828f01a245421a9cc3105fa0d0c1a9865f21ce0cc4314861c8a7725b42c88baa8a07140c69087991295140e330850289fb16943e8853b11f90a5627e82948187022c04380b701864a922f8c4650be1294633980cd075e249a520c6331b7128ce94c863694570ebc57d4a238b0a20f450fc3ad0d2d0b961d682e487d30fa42dc8187019e11fa2f8c019085e17c23f9c3730fe632ba50cc5a50add136617b84d8836b167c3388633036a15ba509c2a322c2338a145c28b01a526c62018d428c6f18e431b80d2902f27442aa89c28567015c159421b8436205a49ec3a124290cbe331830f065d136617889b089a7134c49e84d9127d13564c68016836b36e444185f7247e06d2269c4d509a6252a508cd870181283626c913892d30b9c4b487da940b180c618435381820d4c22e891a938f0bc440c48b7819a033c1d188b6936743cc30882170c661a824c6c63325060c947d48285131926be49c8627128d26b654e863e93532f4c5f6841d1709269666d85c30112183a4cfc4b10d252646310861b0c72431a4c6c5770761262677682450d2926161d8892689fb0a3c79384fc9303008400f86390c6e0a3c23e862092f3062c0ea81d70d2d1f8e49d8d8a87bf0f7c3f149718962139a4b6ce070a9a15645dc480b9016156c2a889ce92d3194482b92328e2b33ec38a8edc92c72d5428685171635202e463854d11910dc62b8861310160dc46ea49498aa62c8a490caef0aa62baa468c559161d1c5613a81710e2922ae2a689c4913715342ad894a910f476c668447797de234458b43018b560c0423b45b18b6217465ee8551129103f607e85d090ef1884490861a8a1321dc44388ab0a12226a4b0d1a31c4a182a23bc4770c410fc61f883f31385257e25484ca8be317c489849519a5630ec21c8d29000225440ca8d7692a3360c21c8d84929f00c4208494da47e1b6c6dc4945995e10dc6564941818220fc80849319e26176c441492185ba0a3a48dd18b232632841358e44853f38cc69e829f1ca924464888cb292333a4474784391979245e5e88c0317de142c5d149119cea10e473d4907807600e400047d581ba07aa2f8c5f10fa923ce283843d0876419c1368e4e91d703d482948e5a026432c6d848d184f627622d8c55b0b61233616b863e9183143428c8f06917f19cc3ed48919b9e19ea43ccb4b0a1a2d5a435c86b0aba153c464486b918a15444e247cd8f9a15742a789028f9b2c142a888fe8f33) (ReplayFast.packedGroup 6 0xe7651a84db136e0e746dc8275114e19d450c8247044e0bc475e91e50e1e1c82453ca3509b626dc55088a7130b1f0479d8e80914f25345c88df91541136e1ce88a70ce2136a453c39d0032229c57b8a350cea2864123898504423df4396871124e609bc17b8b30930b25345c8839d0b4a012c8d08984931b15345c3478d845e3af4390872b0f1a3a7c3258c5a92db2dc42ac8b7889b74a0c91f8a18873b25b45988c5112da2cc426d80190ce234d4349869509660e7444c44db954228d412380190ce2318434a8b910716136c6fc496d85ee0ecc00c867118c22e4400b896d136e263432b8b87070e1544491498d97222ffc7d545838b063f3245ac8b50e5926165c3854d16f125b63388b8f146a258c4a78af692c7089c4aed1f51fd2478a4a7c3a70d292536630801892830bdc17889aa9277325c49bce4308763912498c239046e00d2483c90700f124b650385531405244e6b492471cf92406035808509323d8a47fca831452089c4d548fd88ba4432318c6db0c6123c64e9822714a5210e605824f15ad027e1c08479013e210a44ac8950fb5226644c8f1c91d702f405d83b091cf176c86548dd81b624723f9c22d0eb213fc24f92b707890dce79f8210817302e41b988dd04ce1fcc27d8c5491bb327427d8c5286e70dcc136826b1b91236e0e781d1193d235e17b889385e2268a05cc89309f6373405c8c5691ab327c79585770c6d234e2c392250a89233e17b8cf891970bbc50948c5a0463c4c7bc46319e5618c46d848c191e6224c21b8cc0917f36946b448bda47e311415c48b7803a253a455cda508f9225e16a8f2a91271fcc72146858cd61a144c2486b947639dc7954685819e15dc434431381ae4a2438242af9cce127c73642558bea1a1204dc313046e026c15780d304aa3ada434c9ad1b61018603085c2821f167c65d810e90bf404c91d842f07c6150a421c59f018211e44c8483f84b221fa41dc6250ff3167c8d0460f8d623d7a030c0610c1d1f86201840910691f662ff8e468fa30bf43028e468f4b2d342a98b628c3f187c4e8855b11951d5e07f83bc8e3308ac11783d08d5308bc11589768003000449d82a11b3d0d3e91a87d920be075c955834e8d371534605462b94ea154c52c462996a2154c5b345a7897e45ea215cf130856125228ac6730a290e961d285a68c3f154c3d2450596b2141230dcb4f0aa62d92305c8af0ce6288a2e5c01b005a10449024515874e3172162c08b1a1906d60cb838705d606d425f85af0cee181416282fd06be3a5c17b91b089a3036480e42c5832e0e1c17582c5036a19dc2d784bf0c0a3b0a162c1b5032e07d417582fd0afe12140c886770b5e149c302858506be08f47148e971d8a393407081bd03d21bec361826d008633646398d5a836b065c1c381b505d6005c26884790fa20bac33b867f0f821cdc2d7823d06be065c2ff8e4d13de154c1c082c509ab13544b945059a7e2d1a26ac7c70d623b7c51042c5a4f20bac8fd80170c0e065c0c885af09aa154c95682c5133513561758017132e1c5428244d193ca49e45324473859a267a0dac5af12ba0afc0da90fc868b03d482e432f806621ca196c47902f6151a175c385032d00ce0198cd28517351c2e58d62832f0d1423980170c16065c175832d0cc619ec93c837f0a2a1f1c35887c10f160dc423c828b0fa20fb483e855713e10cb6331867b24f21f043e3878b0d620dfc28a847905161f441f6907d119d0bae19681970c16198c2398017068a19ec41687c10e6e0cbc26a82eb25390cbe331867b0f821cdc416811b06e224541758557161d0cb63058473002e0d142688953032e11cc93c80170c0e182c1a284d109aa15fc94e82c58cc619ec3df87310f821cdc1c6832d1dba0cbc41d86af058a038438c86ff0e0d135623980fc89a3198c33d87c10e6e0dc448a87151209065e305866308e619ec1a28017032e134436f87c70d621f043c5837108f21f4414583ed20fa155c538428b88f2446c90280e90c82189442187f90c3e15e414544d1832e182c33184730cf61f1c35888d706fe13420cbc4730c16005c1a284d50cc619ec3e087370c36154450a8a25071a065c67d461b8cc619ec3e0873706e2155c50b8715144d1356305866308e6005c1a288d711aa19ec1c687c11d921cdc45e87151c3e1354314460b91ea11cc1a2801706e223da2f2c859122511ce1be861b0bca426423988f68bcb238c239d27508e5164e117907888e70d143f0861b0b26181c2f2867f0dbe1f042b8879d098620e445b84e708ce11cc30588552211186e93a843f11c6186c1a2462991aa234c47088e711be0c3c506461b86e21b7a2f2c4bf0a21145628a86de8b8b18ac2e7459b93f602f42b7c8af0ce618dc349914f0aea2bea299c6d3131914b656c89768a2b49e4405421f8b52087a22ec45d16790fc61cf8b74862b0c4c18a43bd836e0ef2128c3f104a113f63ab8d68897b43a47da802888b7367434943e987d2236a1fac6331f510fa60259275126d0d4e32487ad1e763a7a1a5c2f1054d0d1693a88da836b27bc115822f1a5905ae9518da48097012c07381b50cee05ac1c3834a82d734642ce85c31dd63c944c087d107b620fc20680530c6619d4296856f0cea05ac1a284fc86871aa428691ca82532c0c2ad88fe81cf012c68c81290096039c0da867717fe)) (q (ReplayFast.packedGroup 6 0xe0414691fb06523cbc1e8809d0616146c676822105260a3e087828d0852284417b85c9051d0a4e33888a30b3a005c0628d43052610243f0821f11010ca6146927507a10a364ec855313e9083612a806f070202748fd82f7041a0d941c68d751f06043c3a38f3b07a234446d58f2f04424902106c25505fa47ec10683d105ee0a3411087191e5e49040878d730bf6217c1a785530a1e27344da841d06510d3e4e889bb13ba217c20e850b06533a4416ec6811d450a3633782f700de0e0404e83291ef909ee33791be84ab0e1c0374215842a234458342158aa60e42106c06f070e27920becaf31595043e4f8855313a902764cb8553133501be471806f11ee24d44a98309013a256c45490990b2624e204ec06f11ee254c49a809d122a0e0c1be861f120a215c26d8939128e18cc3fc409d92a624d403788f706120bdc04e817d0cd6043c482837f0c3e0d2c42b8d27011e24e41c5884d248217d490a859d19e6317c742410f80de23dc8dd8d750442490449c407b80f60a34201810f0711027617b83b30cc6005c41d8818813719bc6758cf30b3a10243f0865b11020834540406f91c601bc17b821480df09ec30f821500de0884117895b069e1d341db838b12a619cc34b857b0af2453c312893506fe31ec12a8939018a190c08787ad128e249c466879d222e0b7417082b908ce027404d8835006a21fc0848354869f01bc117895b04aa24d44a987b50c8618943fc89ae80df09ec30f837f120a08547be872d1e761ac43a3867300dd09ee12a893904f60852152c22705de0d3a13dc22705de24d424282a512b609ec1a7c7ad0f6a0c3638f8f3b0e9a0a9c74f832119c63e6418681bb07aa154c01342a585de312493a914102f909ee49a895300e63d2c41d8946842b24541ab891518a218941cf867306fa24141c1861f140e095449c8935090a254c297827b128e11e41a78655239a078410a887684f719cc18583230c0e09ec2ca89891d160da430690ef033603ec3cf87a3038205dc39587250dea1b9c91587410d8e0e6405582c1012a0a9212ac255122a0e0c1be8a070c3e241493984db128d09564a9893504aa164e451894684ab28344a9894d0c3e238c1bf8905061624d463d86750b26256c679859d04aa49042fa8cbb1d0a0cd411b80c5110128364718675126a05f493a895b19e62ffc33f87c70f921ac43a682f700dd25364a6829907660e2433a88e312b649d40be82ef0ede1c343a391e5076e091c1c58e26929b0a6433a893519e625342fa8bff02fa2b6433f4a07870a238a501ca210aa6289a341c66d0d0527f6286851903c527e62858f3890ff15248ad887e92cf189c4b349f39046000c34a49c78302156c5c249c3946618fa4b3c01716da2b941c68b2c8d37259c34d838116551a6e4b3838714fe270c5b589fd0d36305c8d38f7d1e761d1c17991bb076e2b8c1c589f28d37271c4e18b6b13fa0bcc34d838b071a2b8c4f9cbed0aa6153460a8db718151a6e53f89c316d60edc3a38737200a09d413d8c1917da167c0f0869a86973a04113872d0e460d2a4e3cbed0ab22f1a4e1c38512cf259c2ad8bec936f123420549b181ba3f5a4d6c5bb081526ae5bd8a370236249205cc0b91235264629f922e931b0f3c2438481229a02523f1c4a9154d000600087e28107020c817496d8a7232aa491c92314f608bc4bf492394f627e2453c6771362012a12ac66d04a921662ce85f50cda3a1462f80d105c23c746724259849e3a04177927e83c728d40f18b311322078c5988259154231443128383136e183e8f1860f0e59096642c8259136d21660f188a684b309645c6885785e2093c93f8e8086d309ec7438f7e85130bbc4b141e386d2078c5c78259171a0a244db82f30c4e190c3d687b50e3e1d3442c4369851226dc0f188568513078c5c78259171a189c17b86430f5a1ed41c38f3b0e9a248c8b4819f06fe3dfc57b41e390062e2c12c8b8d0512078c5c8865f0cf61f043e38f3b0d623d2c4db8603186208847be898c83c70bdc14481e3136e089c7a587ad0f6a1c7c79d874d1efa0da44b68af683c709645c6838712460dfc57b8d751542486c5c48b7903c6046c670499f8e961ac47a5428990062e2c12c8b8d0c4a36e413a8289136e0bcc4cf8b911e560e2c1db87470e6e0db48028af6933f0bcc39ac65f21f10a264018b8b05122bdc4018b8b1b7209d412c8b8d0e6a0e2c7958b910c06346c61887c1044243da39ac735200925b61c08922900716bc00c425984b200621cec76f100509661ce8625146a09642fa8b9106a626dc4b6898d86fe2bda4b6c2590bea2e444b687af0f8619fc1ce8625146a0d4c4db898d1efe13bc5bc496d873a1894321839d0c4a28d412c85f517220d4c4b689b6931b1cb4358864312db0bdc4534353938e0d4c7af425984b225b242bcb8f15ee136e178896284b3136c33a859d10ae16842de84091d0a21845bc825910fe26324a6c6750b3a16842de84091d0a48c47b444db89b626dc4a68b31146a0bc41ce8633171e258c4c8c37d15ed25364db82f1154228d41138e8123761cb479d8af70e461d1c42cc38106d2248a26dcaa109b617d45c88df90f823cec51a8b7910b20e1c49148a787062cc226dcaa10b3a0e742df85bd2402088451a90fd172219b47868b72873b25345c88a3509b626dc1ce92791715) (ReplayFast.packedGroup 6 0x1ae4361817d051e1af437f80f31c261214263857f03423212147c79b00860a6414e828d9c66298c72a41e1818a3c4c1f086b90d861adc389809f1ce203bc65480f31c2603a469e80f51cae02ec22884c1175a22343038e55057a194c14e8191032a0a047008361176e061a0bece6903c205f473341e1818a39ac35b8759013e39c40778ca900ca03a469e807f01e6384c07a8e570932487c63184f703c105f673486b90d86027c73880ef195203a469e80f51cae473c089817d1cc9031604f8e7101de03cc70980e91a7a03d406a8213047e364c062844f11ce474211fc6bd0dfe1ae4361819d200e20ba109c1bd03760786736810f8d22398a062ce670d7a1bfc04f8e7101de32a403280f31c2603a469e80f51cae03540628499055e39a42c286910506398c70083b5207d031635b807f18c6398c3488e6d016f1fcc0a18dd2813f03bc65480e91a7a00e406a809f018a444c03c80c51cce12840878e6d01ea395c16180ef195201940748d3d00fe03cc70980d50d6e02dc3b281b71c0103160628e6b021e39b404f8e6501ea395c0748d3d017e02ec2278f1d0bae3c4c1e5852f1cd21274243846d0eda1b2c0bec2f120dd043e0798e13037a03a469e80ef1952128c07a8e5705860314735809f1cca019464386bb1cde117c08791131932388c7898e6920da0a647a1410f97ca32a2062c09f1cca03d472b82c301de32a403280e91a7a00e403f80f31c26035421e90d10d6e031473684a3037a1d92062c0d501ea03bc0748d3d01e6384c04f8e65195200e421e90d119321af437f86b90d861aec0328e57017e02f405b8e01032a06dc5358653012a024c0f384b5190e39a472a848505320ed46c984a107ce431c8488e6300b6399c1ba861908860f8468487c50b7902de35c86c30d6e027c73280f51cae0b0c0778ca900ca03a469e803900fe03cc70980d5016e318c3b28e630372374c08480c5090e39a429f90c1031e064432980e786f23952062c097012a0a740c890d51ca902de05d80bd016e128424e8e671cd244fc29f883d1e3d027e07a8e57058603bc654806501d234f401c807f01e6384c06a924f1cce128404f8e6b0876434435b8c630eca398c0de81b7037239b47008dd31932042407780f3017602dc6158c830692218c108853d1e7d027e9278e67094203d472b82c301de32a403280e91a7a01fc0798e1301aa115404f86cf0d86326404ec05f0072473c2dd809d047e0a6404b84851359027e0798e1301ea03bc05d81bd037606dc0dc8e6d1cc638046e985d7214614f480b83a720be0e1c1098c98813b103c3458485105e364a04dc66b1b6240ac34a406f80de0e0404f84dd013a026c1848e9f01360274146806f018a0e0404f892105e60c8c00b810f0e5a3cec35887472279027e062817d013e0d94073417d81ce027404d838d1bd9039e186809b018a027417989292035031604d80e7013a01bc0be838103c2031414984dc818b0274073817d051e1fe40f08625090a03120f0c0e702fa0274451809b03c2215c186428f81ce05f4451809b051a0274147830f0526078459a888906190a3e073817d114601bc1c0809b06460c9c14781b5021e0d5426e417d81360a3404e8505054a05f41c68ded14c90a961c0806e85270bcc1c686b50e29026e04d892d013601bc073809d15860e04149830b06260a241138e9f15ba1cb423c872311463af4152827511124044567431381360a3468542a581362b042a98ada83c30a343d241799e86421427240c585de0a94321409f851a186a04dc0e7013a0a64037817906260784315838114ca0c3426e80c505e6026c2f58783087e167c04f41e18626039c242828d013a01bc1988381069e24840be82a5018a026c7af83270c4a189c3fc8328813f027c3fc81e10fc21894637899f076e0e2c13d434f813a0d3c8f1436589b6027204dc5f501350cc604e822707220a34314836501390c4e04e831306620da46098391046a1eaa1b4c06f07020d5414783a5013a0a3459a836585e63df43968f3b0d621d1c7a58c4f076d0d560378381051a027411a90950f221cbc7be927b12410cc631583130b320c3404e83a524f64252189c3130bd61664073809d053201bc1c08a65061a1c6426e88a322ba10fa189c35506250c9e037838106c90c4e073828d013a01bc59a832707320e04451828f05120da20bcc09d02f20c3427482bf0cfd0c361468a0282f3039c242828d013a01bc0c88227061a0e044908f7d0e5e1f240bc867e861b089c17782150cf6346c3248e9f0e5a1c4439191e504e60a8c1538c2100720c4a10ac2ef044e1f0418687c881cf08545e280e71489085604e8215044e291210aca45013a0a34198806f070208546f68f7d07161cb479586b104ab18947af40e7813a0a64037867724f209544de87c101ce3cec1108f7d070208521d2c09d05321c644f7855311e10e66607855317cd0e460378381021d0da65f48c1086cb2c4c2a98b2486ab02743b787ad05e219121a7c2f111690ca60378381162a154c5934293950e154c545428f92922c4204ec09d051b0e140374255978a19ec33f8661074a2b242aa8bca813b095404e420d8b0630ba087cb170aa62ca204ec429041a47ec1948f2f051a0f440378381013a0a4c202910d021e197c33d87c11e763df4110828e852708344f2842900de))) (q (q (ReplayFast.packedGroup 6 0x384c06c8a7919163f5c37d829905761bbc0bb8feb0a5e0d8413b856d1602395209fc0b71b2603ec24f84f7195614bc7798e65027b2ecc7a98fb8813b13dc27f809d1cd504de0af8ca8818b36641f440b7816e399c25381371e3a03143e74137816e399c081c4511cdd040601f90d0816f031409b8d3d016e0d3c6e940b7820601bc05b8e6b0202399421b84fb097e078a09bc103016e39ac0808e65086e01bc25f81950206040404782190929040e05b8e6b0202399421b80c500860f1c69e81b11cd2121c0818dd3027e32a45358be5064e1adc27b874f027a39b46168e1303b6083a081c1b11cd2126402180c5078e34f40808e65090e01141e680b71cd610dc037857f09f64084484875b0ebe14bc3568f190ea60fe453985211c02065c0818189026e06320d8c043018a0f1c69e8417016e39ac037857f0432374c27d81b1055e1624709823118fe3802118cd0314f1086605b8e6b0202399421b80c5027e32a45f286b70eb22ecc73690c106d106c606280b71cd60404732843700de15fc27d90210ebe3c643a98a730a4238041f48103183d06561868dd28203493c73380b71cd63bd4654843b016e3bd465480c5251634f49278e6700ba39ac5f286b7045a049c08081031ba6380427d8a72816f02dc11881b1032a39941ec842b08190656136804300de056465482311a7a00e406b807f00ca02dc2bf858b0b0a129c7098e6d037a0cc4734849b079e121c0ca8e0101120ba43ea83490eda1b2c10c86d686930ecc73480c508da14bc0c481d51cc60ed47a68e5685d3035c01c81951c02022424381bd00ca010c37d86f90d86436c10cccff05760ba406982191cad06560ca898c86634c1405b426d853201bc0628159195208c469e8039016e15fc2c58585089e384c73681bd19160dfc0ca8e011e26400408183e30da108c602180c502b232a472982311c660ad41368e568463010c06282b71ca502de0d88e6700de03140ac858b0b0a384c73680b71cca050c2948dd309fe0d2468040b780de162c70985851cda056465480dd1cce10e401f8079016e1ada0d8c52700dd031606281b11a7905b677a8ca8818b03140d58e0081ff39543298e56818b0314709816d195200e406b82311cca01bc0c8857f008629e437e86fb0d761b843618be5012a10d424280ff12be163207fc06f0b0a1034736814307b2374c73380ff078903161188e65032201bc0d28e01018a06fc2c4858b1cda39ac6fa86e30dde497c29785391de639a20b6c2311cca010c0ac8459027e05440b6429383ea384a118c23101ae03641498ca8846301bc1188e6b0662374c0ac804507da06442bf80431952162c70987070dfa1bec35d86c317ca02548898e6f090a129c3a243318462050c73542318462374c0d5833106d33804037857f087a2f9435e86ff14f204f47094331827e32a2118c045032201bc2bf823109f613e47338e6d0662069470987070df61b0c04a8485090e44fc7344331808a0644037857f0662121404a86c70dfe1c1c1b2c5891c250cc670080ff037e01140c8848b012a1b0437681770a5e3bdc29a8e68846301bc1c2804503220da43af86c706ca02547338485090e39a477b852f066238040df82308663129c0c88043227e06947368e1309720cc42654369832201bc2bf8f190dfe29cc3838e01034a384a1b2c3cd086e01142bf8bb30846107c90f8e6d0b8e02c42508e690b1239c47098c8b05322fc472b829d184a39521aacbe501ae40e21a7c101258104b63ac822d083e004c0964349892634f42468e691cde12641e983491fee109a1a4cca901ae00e4242805d0eb61b0c04a8191032a3254700416d90fa05b2198c45319510cbe25484cc8653495428f432788760c3a189c43b09f60c3e7e78be4861b13ec0f142a5a49e399a149c1511c250a3e3168e70851b1acc197423f8e861c040f4421399023802107c1950a5e0624700420990060fe2062c13d1ba5027e35d8be4813b05346e9404381aa03d407480f301de395c69e8e13195201fc01c8065013e39c4021826d00f238cc21a8213239e03147339113013a16ec1eb86c31caa26dc15e8e6909321b3a062c09f1ce203d472b80ef195203a469e8043239e00e406a8079086a239a021c09f1ce203bc0798e1301d234f407a8e5701aa02fc05e86b70d721aec3a786c3018a10d4109823f1b2608247368043249e399473785db0832105431f83cb1cd2181c243849b08dd010e21a8ca900ca00e403f9113055e017463188dd1cde398c72a820f1c66010c7f284850322065479290d51c01083e4d685bb090a110c14c8096841332a40ba8e6b007216140f0911300ba39bc38484850086025c7198299053a16ec2218e5483c310d40bec8e71cdd05d621e843b1cca39bc0898e66818b027c73880f31c26084c35e86ff0d721b0c35b86ed01de32a40798e1301d234f407a8e5701aa02f40628d93033a082461e81e70ca638cc14c83b51caa431c1078e6306c2427c7f58e00818b031473586b90d861adc3ac809f1ce203bc65480e91a7a00e40798e1301ea395c06a80bb02fa0784733828f090a0a4c15284571cca2ecc736817501263f943298299051905d60c881951c02040c0ba42a58d721b0c35d8ca900ca11945d68ef30c2e395448e8653055e065429f8e00852703d472b80e91a7a03bc654809f1ce2) (ReplayFast.packedGroup 6 0x37c72b84a5091e0a841598e67087602340c8928d027d023627b80b71b264a2c1f48e6509e20ca45d94081806e34f424784af016e364c0298e0101f600dc69e8e6b008602347328081014e02940718191004232a47dc84b508fa1b64054852f2011020605b8d93011a399402484af00a6380407d8081006e34f473580430532031c010804d00ae11f47888ca91c6614bc3038065087a320470982cd05760a1472a820504fe1c5c35183cd05a1031e01b8d3d00864382046c0371a7a010c10e838720fd01c62c484cc80a700dc69e84670086123c0298e6d00e2064429b8c27195200ac06f82b51cad01c60388541008600dc69e80531cda123c735808d23d6072c29b928b1c2632a425c8e64811b010c01b8d3d091e219404680a3184e00743fb408d80e2010c01b8d3d00a639b424784a51cd6023423381a7237a384c0de80c708fe032c65480dd0055032e30382bb009a038c01a8299050a08042d68e5504fe46e413640c78b0202dc6c983cb07b60f847328e6709e210dc27b85e080e3010c01b8d3d00a639b424784a51cd602dc6c98eaf22a63bdc23e81a71cca399c1e58e1309e210dc2ec4053891e023429f81d713220b4c01880210b561ccc0528637212d00de73580b71b2601040638e1301b206740298e6d006e380429f8ef31cca13c40388dd3133a15fc14140718a7e063c8604037818e384c0298e6d016e364c0ce8e6b01f606dc0d881db006e1b747dc82191cca1bec77986ef00e100de37e8036818f39ac04680b71b26084c65480d70196399c21d8be5018e38040cc84b501e2083c73240c78426119c0c480c71cd9032e2338213031239b465480cb018e3802065c3e1016e364c0cc80cb069d084e96e829d1cce39ac10981451ba602dc6c9819505ff3bfc736421388c639ba0e4c1451ba506569118f1b1765014e2338189016e364c73580d9037a06742c081e900a61bf47328f61176606520c4cca901ae00ae0158e6880ef02dc6c981cd03a6084c709402b9cd632a402184a50056133425280b71b2600ec0218485091e123469e8e65087a01e41aa86b7032206740cc873d045a384c7009223110a32346e982bb07660efc82f8e6306c207241cb402b9cd602dc6c98ca9007600ac24284bf091e123469e8e65087a13c41aa879b033a2efc59782f31f9900ae654804305fe00ac43391d1256a111c1598e671a7a01dc0c48e0085ff39ac05b8d930076399421e80790d6e1d645d982d19cce0a861f08e231cdd0a7e7e78078811f0a6471982a11cae023c14f82d100860bfa1a7c08d016e364c0208be506aa121477b89910a5e03c4700434988923c4a186c48d004a1edc70940f1816e364c0cc80fb0d6e1ae437686c301e205da0e0c0b71b2638040cc8ca901ae010c73284b51cd6129407fc58b099903c605b8d930332010c0e181c11cda398c257883101e203fa0c7c381031d039605b8d931ba606e40728485105e009c360857f0e9e152c6168eef1ccd03966e980e50dba0b540dc80b71b2603e40ce81df066239942438fb9004e39ac2bf846106190cc66e980b7249e05a47338f4f0ff50c360218ff90619039616a80b71b26067406c80430d8a1bf44178707090a121c2bf8e6508b20394186d1d710290b5605b8d9320921b8c3618489105d09de242848d091e09dc7328d3d0d8a1b1c361807f01b21b8437f830d1c024b7416a430d816e364c07d8a790a960ef216ac2d503ae14fc2eb42e9a092374a16ace6700d602dc6c980431cda0abc0de809d0d9e47cc15d8dd303a62192012c4a5008600946548461099500960128e67016e364c03a80dd05aa1adc35e86ff05d206440ce8d3d1d5e4a2c613853f222639b43f98dd306fe417a174c4a5008613342bf858503d206f473642d581ba02dc6c9803b094a010c03c84350995009673381df016e364c70080fb032606dc0128ca90076037416a86fd0df61aec377807902ee083c88942d583be399c0128ca901ba02dc6c98e01036e064c252804303d215fc26484350a963202012ce01094a02dc02184611e9e132473681891a7a013401280a2843302dc6c9819301f639ac10c8fb919520a760298e6484ef02dc6c98485091e20bc69e40378086219425280b71b261bc47f580371cae1d7416a87b2806f02dc6c980fb036e1bc40bb852f008621941368e7101c206340f48e6305b609dc73580371cce0f842278f21216a16942174037836e020403584a1006d09de2bf84a50b0215f4736426d85ae0b8c72b818d1cc5014e1ed805308b231b210cc0b71b2603748be84b51cda399490e8ef31cce14bc21d8c80841f14bc77941b183be02dc2838168832b4b74733418d81c23f5203bc49f094a15fc04680b71b26010c0478041031a384c2c581cb110a39ac15d84f7032a02a40e481c71cc6374c16d807701e2042472a8e57053a06c40498191030e0d840a28ca90876241c35b87130eb240647ce41b19caa39ac36286c11ec21c4c5d98e6507b6491c24686071b7242949618e32832b39ac03f84a5011a010c0ca80d701b632a472b80290eba15ac73283db248e12346dc8412832b13dc24f806b1ec645147b0852f17663bcc732418d80fe127c03580b71b26010c0de80d9033a3f5c0f482bb0dfa219437081d31ba613fc8f94189816e364c020807f093e01ac2bf80fb0386066409f8e6b0b16)) (q (ReplayFast.packedGroup 6 0x399c049813d016305347354093816e364c0c8819d252e34f2047c00b1cd2001424d80b71b2600a441481d30afe38040c9896c811b010c16082bd0586398c72a8e7101163fb2015c00b1cd2004473280b71b260014824802b19520b5469e8c73016e364c07c800b1cd2126c21a845300a6399a015cf190d7a1b8437e80ab057602dc6c980111cca012400281bd008601d403c9113086a129c267857f011a07aa008c005037a02dc6c980110126374c05890490dc21bf401582bb0156023a015c0050126374c05880b71b2603e40158435001639a424d81bd010a1a9c3ee80dd1cae223c65440b189fe0a92049cef50126380405880cb8a5e063c67840b58112010c15d80d3095639c416782c901ce398a058d24f1cce3bd40498e010162002c734802b1dea32a406e8065086a0044002849b037a02144d886cf0afe1d9c6168485098d02c608481d30112010c15d80d3095639c416182cf0592395c7318e5520860e1486a40939952037405b8d9300ca00440058e69000a126c0de80850a722acc37386ed016a1be415d808f83ce02361d982ed2086395a015c011005639ac0468e010112023c0e98093014f05346544093801639a4002849b037a02dc6c9804300ca00ec06e80790d6e1af43ac874f00d21bfc15d81e901a612ac2538e711cce0f4c90f924d0ac618bc238408f800a02dc6c98dd3011e32a401d80dd00f21adc3f982a4811f00ac735845503be002c73480e51a7a124c19881e2811b00ac7358005001639a405b8d9301f614e46408ab319521bc4370814d1ba60f14152402b802200140de80b71b2616040b6803b21a23dcc6424011816e364c0c8819d251634f2002c00b1cd239b400284991cce004490e8e64802339b4015800b1cd2001424c8e67093a39c40f08e6b016e364c0088ca90076434435e86ff0d721ab435b87130162125c02184f1079e0fdc242848708d611a469e8c81010e38040eb800301a600a472a826d1cae06448528d991c6500460058e69000a1264733849d1ce2114c0be4007816e077c0b44005800e39c40158e6b000a05d465480111dea3992008c0071ce200ac7358005086a10dc0be8e66800b001c73880051cc606ec0158e6b1cda002c7348085016e364c021808d195200ec06e90d1011e1ae435e82c1196a1b0c37f8e57000600440eb8d3d1c020aa40c984b51e0a3992046c0071ce20014731802b1cda077c05b8043014e032c0468cb50126000a065c02b1cda01ac7338e6b016e364c90e84531cca13c442840a79cda00ac0ef80b701b2038469e8e57010e00a4049c1db02d102360038e71000a398c0dd800b1cd2021436786c30eca1be40498011837602dc6c9819d187a06340f382991cae0ecc5f84007800a398c0dd800b1cd2021405b8d93059e001c73280111a7a010406c808d02da023e03280a6811b001c732802b1cd639b421a808f195210ec046408f802234f405b8d9301b2001c73280051cc60b3c0dd8e6d001639a4042921d1cce01ac3678e6f0d863d740478c3c814f3d1c8684011800e399478283872515001e0028e63059e06ec0158e6b001639a404280b71b2613c40418ca90022001c0358e67018e34f4053845310a1031e24383d48023002c7348085005639ac0028e6303760b3c0418ca9016e364c00880a71a7a0364243928f0d9d029e21a8c728023002c7348085005639ac0028e6303760b3c0418ca900220364049cd3d0bce39ba008c00b1cd202140dd82cf010632a41e780b71b2613c40248f630d9e421c36e87551ede1be41fb8485090e34f4026853701c6064414c818d1f72395c00890d71e063952041c065087a03747a38100800b00ac0ef80b702de02dc6c9802b1cd6020c73284f11cda002c7348043000a39c434e881d1a7a022424383d501f63802002c0b71b26020c73280491cda077402184a9104639540ef800b1cd20b2400287df0112021c70081b31a4234f43e984870f9500160058e691caa182473280431cae39bc2318f5d1c66429438e876d1f8e0012041c16d005639ac041843b0549020e06e80b71b2600ec73681dd008612a44118e5521a21ae436180831a7a0674049865305320d1472b40838d723d2435b87130d76037405b8d93007601940ee80430952208c72a838b001639a40438f05251620743f187df0532064473891110576395c78180830502429400881b71fe502368068e66810331cc69e402b805639b201bc0d901ba137c69e402b808612a47dd802588be39ba005c02b260a020469e800b1c2602dc6c9819d006e3994024802b004a121413b8ca922260d52040c48f0016384c01593050049002e0158043001634f4252848f01fd002e01b802b02be002c21a8f132225002e05b802b006e364c0058e010332057c6548e6500920d5424281c0801701fc01580b71b2605246e980f9001639b40e3885305760a8473382af09fe1a9c06b813680a70f1427f86eb0ec2408201bc02b0692129422a830c805700dc69e802b009a02340298e650922113444f4053814e064404683e1095a014c70080811cda070c05b8d9301f600dc69e8e6b1f721b6437681770a5e37ba053c0371a7a00ac0268043188d023601b8d3d005601340218c47010239b47358e67005602dc6c980531c0203ec0c8813d053900ae0408e6d00a6380401b8d3d1cd6119c0218ca90056) (ReplayFast.packedGroup 6 0x1ac0058e69010a02dc6c980f907a6011c34f8201000a384c0e884990ece11bc3038c2d0a5e00ac73181c5006e31d405b8d93008e3d2436180051c2606440d3811d1a7a088c04c403787660e5c1b081f3031500ae1bc91f0804b002c7348e671ba6001c013921f086a0f4c24c8011016e364c07c806b000a384c0428043025e0f145399287064639b47008e631fb238cc023802508de1da435182051caa0efc85040258086022440e800b0c0e0092013c0b71b2603e40058e6907a61264021875b0ebe1d9c78c846f078a29cc94386071cda38047318089103a0096888839506f21a3c10d40119ba6399c0058e69016e364c654803b0022009c012921e804f004405b8d93195200ec0038dd301f2002c7348e6707a6126403580051c26021421a843b1cd639bc0998e71004e39b40e383c51ff61b8c37582010ece1d8423784270c0e444431786a701be035c72b8d3d05523ad2013c0051dfe384a008c0271952001c6e98e67000a384c27f84fb1cda39ac00884351dfd004673380051c26002c7348f09002214bc2498c2d1a7a027c3b44027816e364c654803b000e374c07c800b1cd2399c1e98499000a384c732911300a6009c73684fb1cd63c242978c2d0ed21d541fc85af1cde117c00c4011800a384c2c38043065d001e05b8d931ba603e40058e691cce12640028e13008612140038e65090e34f4008911300a639b42548070804f012481080258ebe1d8478c86bf104a47ca008c0b71b2603e40058e6909320014709804d0a6e018c0af81911c0239ac0df843709f63ee409686d8800f374c2428e67000a384c02180071a7a00446548459004e39b40e38024804f16248eb4025800a384c0088ca902be39ac27d8459016e364c0058e69093201ac02191f30dc239bc77d8e570996321c2558e708023002c7348011062639aa008c0050022384a003c005000e384a008c455209d001e0d7928a800b00140de800b1cd202dc6c980111cca01240128007004e10d4230844f1952399c06e80790d762402013c007004a00447328005037a002c73480b71b2600ac01b8d3d01b2121c41780270d8a1b042b186e100d2412403280a71ba500de0038025002200140de800b1cd202dc6c980771cce00dc480808b0dc2020a03bc08f00ed022e01280b71b2600447328049000a06f40058e69006e24047b086bb011500ae03b802b004a002c73480111cca0f3c05b8d930092001424d81bd012634f40478e67006e24040468f610d761d9c23683ef011701e490f808b1951023e0058043011d024e1e78487105e4534236408fa0020f8c0108031035a023a046c025001639a4002849b037a021403580370d9d01de015800b1cd2004473283cf000a02dc6c98e010a722acc37b876d0902121424383ef1a7a32046548537070e038a015c0b71b2600447328049000a002c73480771c0203ec0c985390056047a03bc0111cca00140de800b1cd202dc6c9808d0afe009c69e809301ba03846548e57056a01da049c08d000e024c6e9814d0139009e2438026813b15fc01280b71b2600447328049001639a4002849b037a15840428ca900ca26c47b181910d7633c403c8543222613848004093811a15fc01280b71b2600447328049001639a4002849b037a021402180f9133a031c35381911a7a13fc7339001006200841f1808f8da20dfc050408d800e00940058e69002239941e780b71b260124002849b037a021402184c7099e12142538e6700d600dc7b186e10eaa0fdc041d113029a02741744077835a3d9a003ce6b002239940058e69016e364c002808d1c02001c065800b1cd202140088e65000a126c0de80251cd6020c65480b71b2613c42c0808f0eea024c21a80770a39024e735808f0eea02dc6c9800b1cd200140088e65011a380424d84f10b020f3c02180070126159428e8781086e1d9c733846d0157129c7e3409383a6158400584f72146399c253900108620f8c854854304f9023e0058e69010a00447328005093606f4012808319520f3c02187590e9e1dfc5d9846d0aca399c24280772191023607d81930a723ee4015cc23156500960028043005600946548077011635fc733408b813a001203bc45308c2399c27b8e6a804b00ac00280770206399c27b80251cd501de03a8011001601dc8898e6f094e10c42ed85df1ce241cc1f282cf0592398c1038e5480ef004403a82bb016e399400281df0086022c73384a7200200b4069807702c9022e05b8d93009202ac03c86b70576002c734849b008641ac3f985c71ba601dc14784ab1386006203bc00b1cd2074c9148076805702ac05b8d9300223994024800b1cd200ac6e9808b195202340478e6722260a7a047c2bb0086129c8008431005a40f47378e630bb60b3c738408d816e364c0088e650092002c7348005093610d403c86b70d7a1d643a990211cce113c73585812165022e0058e69002239941e78005016e364c045843508a611847338f511cd5022e0158dd3011a395c15d80111cca02dc6c9808b01f6380404481d30f42399c0f184370161022e0158dd3011a395c77e8e33015e02ac0088e65000a06f40058e69016e364c021808b1caa32d416482051cc639c43328fed10521bfc04480870afe34940f4408b8056374c0468e57057600447328005016e364c045808f1ce20b3c73181d90f42)))) (q (q (q (ReplayFast.packedGroup 6 0x35406c80dd03ca30a44f78055097e0292026c435007a05042e3804d00a6017462b8ccb1986177496284fb194e1ba437582030d561d84059825280bb434413486b7045a01742ee8ea7258a37a202ecdd1258a396a029c5db0bc6332c1348e60809b10d401e81410b8e013462b81b902621144661404d828210d42e390d10d6e08b422b805308a20132029c4a1258a41ac6ef404da1a21ae435686b7045a3a746f08c7d02561434717403d8b8e08f471e8cbd007a434413486b700061d642ee85e31d323a4402e84248093077c283823d0646198c1af867b1c7a05bc3e388ff022a1ac44168edf12f5011e02184630c09010e0208941005608f417e8e471d2e23fc1af83230086011c0268de700a6055c0248da880a708f474b804d1bce391c1148cc919460cd406e8323047a391c02980790d6e08b463e805d8a1a23c2029c675086a10ec5568ea4809b0cec0a58ca2809308a407c87a70dc63d24277819f023d011e17e8941005608f472388ff07761d243e1867b0cc21d2c3588edf13bd010e11e8e4700860eec3a487c30cf6197c02440438646010c11e8e47008e01264fb822714ed011e74b8cc902ae36a40a58de70f4e1b8c7a48f1901f2019c11e8e47008e197c68d87c70f7e1c44138824b009225ec3fe831b0d4a165c32684d711e101260cf90448087077c74b823d1c8e141c03a806501ba010c0b38de7022a06e471c8247066e439c74d8e89058e012439a8a768093081411389f70cbe346c2e486e50f8e1eec32587870b89010e19d82691cbd01064a08c2f00570bf411e84d912461f443ec806f0056136417e8e3d06be01044008aa48083136417e8e3d06be0104517876f0f5a1912020c5271c8a15fc19184350b8e01042ad85230ef61aac52c876f0f1a1c34610826e808301042938e451c8e207c4748a590a9a156427784ed14da292c6c68e4110f60fac02e81230896189470b803480831dbc413402b89b208f449182fd0fa238f4037835f0fb222cc5524027870e00ac90283850a5e121424a8475004e15ec29f80d303660104339804280830bf400b84d90081010e6d183ad0d2a0b840218141024a20d459b404395520d32020c35f203e0102013c385070e0bf401592050a5e121401385450ca21a5c34982e31fda034c1d7801706be1364020ce8f1a96386c6ee87571c09009e8de849508ea0e1c0159205070a0644242817f02f6034c15d802705fa19c43398433002e0d7c09d84d91d1e352c6ee8e1b1d2a3a44728807f01b201140dc849f1ed500ae902802b0ca201bc01bc02503dd00ae0d4923300dd009e50f85d2804b15c432b82e30d2d004613186712291002e4309148800f36b48628d5b1d1a3a5c7b686c8800b001c9138ec6800700140818002800b002c01280111cca001c65480051c26010c21e8fb71cd5002e00180251e3a008405b8d93000e32a40028e13001645b45f280df1a7a395c0d782b51bb1002e0058e69004e004473283cf016e364c0038ca900761ae43568208804f000c02180aa804b129c0014011a49e000a003c0051c26057c77a80051c2607247358e650006114c0218fd91c66020405b8d9301f2019c0058e69079e01240028e13010a004434f86e3000d00460058e69079e121c05b8d9309e2012401283fd01f2001470982250242004436c4025816e364c0028e130ea200461168007a4460bfa001c0051c26000c0a280051c26000c7338ca9000e10ec0a48e6a800f0044003800b1cd2399c0028e13061e06bc69e4011800e00147098003001639a473383d3016e364c02181451952052401d8e6b064e10ec69e921f0ae64a2c3af86ad1cca1d4c7ed84f1090a031428f4007800a384c00181cd1cce002c0218007002239ac27b8e6d004a07fc2548f091e02142442a8027026a14548e685b8804f001470981cd001644ec8518548804b399c0088e6b09ee39b400283648023001470981490005001e0028e130006052473380051c26000c0e6800b000e44ec85185491cd613dc73680051e12384a003c0051c26001c7338e6b09ee39b40088ca9087600948e680271a7a021c1d68820804f0014709800b1cd2399c1e9849900862f942548f090d6e20c429786910e9e444423840259cce39ac27b8e6d000e32a421d80b71b2600ec0c88043004a34f41aa84a91f8500960028e131cce39ac27b8e6d0016069c2a48f08802300141494007800a384c0a280039cce00147098dd30022000c27d815f1cd5000e0088007016e364c6e980f9001639a473383d3093201ac0028e13010a009437187670d8630b4237852f0c0e000c73685391c02009c0c881a71a7a010404a80db01321a7c72b8299040209e475a8e54804f001470981cb038e02dc6c980f9001639a424c80850316057c73581951cca39bc77d928b016a395c6bc8d3c8007399c0058e691ba6001c01286e30ece30b429786e90e821b0c37780051c26010c0e880270006395401580370d22398c0268e0106fa34e2026c2c7076606fc1b1839680570644026802b1c0101360c880051c2602dc6c98089034e212c69e8e570082036c04a402b800a384c0e880430006395405b8d9301f240a408740279cce002c73483d30932374c0038027084e0094371876708de30b43748741243e10d400880431ce244443178fd91c6600ac29a8e00806f001463a8e128057) (ReplayFast.packedGroup 6 0x426c3c48867004d01262b88699005e195c328923303aa0014042838106560b7c30890b903220b9c29390a12146150c91d864f1b6215fc2978019011e187400b869b0bfa3b5c70c8dc7012a01ac024823e811f15c432b865105ce149c3c48542810b00141738527009a15c434c8611005e195c32892332142075485185432476193c6d8852f011e0cac0c390b905be007401880930032021404b848f1149025e2bf83890c3a0a6400b8d690d3612142fe8ed71c32371c03587810d8602540248c3d012e01146da40958516359a049c02f011e383400282e70a4e15c432b86510a86193c6d888671035023e2b88db1009a001434c8611005e195c328923303aa428c2a183a910ca02360778d5680d715a42b3841b09463b52031c571094a12ac1d5404d811a12ac035808d00c600140268371084215c4017926f05ce149c84d8127183e492407a801f09ce061415c838880d70134046863900c600141b8802f06ee0b9c87981830f2e0dfc047865115aa14a4083806a811f0134309806306ee023c335865a811f01342b8806306fe00bc309926f1c22004a046c571005e013430986110cae1a64328923321421872026c0630ae2023425d80890ca248cc026869903aa0dbc845404d800a02342b884bb10d20b9c879860b00c60564937802f20c602041708c1f00990236031808d0cae12ac044408d8ae219442a1808b8f9e35a2044c0250c7e195a031c0630ca2020a031c063010706ac91940638356196400280250ae21a5c173802f0a8e17a41c08479070e018c26288eb15aa486c0ad814306a2438c035c0c10025018e2b885470cae001401284ab0bd211e484d4005a1e615c4002806303ee069491985470ca20094239803680c715c4002926f005e018c03583ff12d21944469406b800a157c2b8926f02a243cc0c1806b0ca2193c2a192332476020c699885307521a6431b92470f9e38442ff85f081070554002406b800a05543ed4005800a018e6db86110ae2357c45790f303ea25c454f400580c600bc8798571000a327c34b86990ca218942a1923308ce428c0e581f90c6e0b6403580170d36020c2ff9280810723ec5708ce880d7327c1af40238d3623ec56680230e722582002c1f921e621bc0e7802f0cae194491990a100d6034416f83a90cae194491990a30ae2150c91d864f1b62018c01781f5244a00c4041815d0c3a005c23f869b097e17f40024085891a3f82035c5710cae1944432854280c715c4031858b1129018e017857100c636c432b86990ca2193c91990a3214236e4035808386be310a035c1f510a6491c1d49225003a400c2de40638962018c31f81f903e228ca031c4b1005e15c454e80250c72194432792332146018c1c3837f244a00c423f835f0b16491c25f80eb0b85018e25880250ae22a7431c864f00c611fc750806a80ff15644ec406b804200c47a189a480c712fc923881a805f07ec03583830ae244841be82e7070a01fc1c9845b0d320e8c45d83a1030e130c26280f501de00bc031909f1b72021203fc38500d60df42b880830176130c03f832500c617ca03fc083098a15c42618b83070a0df405d84e705ce01fc29487fe80ff15c404180bd098a03bc03f82e707064484042c5290bfa098c11e8ca2810701fc1c282e700d60e0c2b8837d21e620e445d885d193e19449198083019a18e4170826500c612fc3019085187d020e2b8806b21e620e41c2909b01030dc431f407f870612f203bccfd147901c67158e2c807f00e401f8d6080d715c41be80cf094a0e142734069870a28bc21f8571070e0e044bf8a1b05e601a439d874b1b4e282c6bd8db680d31e3c358842d10221a6a033c5f50d050196292806e80c713f482a405fa3f216fa02ec80b0dbe281447a40559226201a029c2ab1f4901361af8c988093036406d8e20808318cc49e83250ce20102023cd170095010e4c090368007093c00140418b3a2904406927118de49748638cd717c100f632f88910b9d00ae67592411412017c7d640158c4e0bdc3be4013802a00f4015801305e243e432390750b6500f60158013002a1ca401e823d0056005417e896f12e60bdc722850d12e900f600a8013005608f428384450c8e21b417e872912de25cc17b84f31c7a056c6c6401591fe0bdc01e8013045e005201ec02b0cc243e200ac22b12e9004e015823d05fa250402080430bfe18142e38013002a0d7c191803d1c1e054c0a3815d1b1a373464b80470cc219ec3e4874d077621e2023c0f9007610d40978f190d7a01e405480ad02721144721403d80560104009894111fe0eec3a387490f8619ec3248661007a13bc478403d9e7600f200ac941047a0bf471e8e1b11fe0eec3a387491e761f0c33d86490cc2005408a803d863e297a00ac23d1c7a368400a89ef0a2e23c200ac1f505f623c408d8a5e8027010c30284350bfe171c0208941005608f417e8047009200f41af804d192e015486886b70d721c0c35680131b9a0cec0a083391c62363471f82cb04a6005479b8052802710d486886b90d5a1adc116812b258a31f40098e430a1a112c1fd8e4080ab00fc029c4571c81013647f8229086a00f40ef85c70a0e01340b3833b0672014c86882690d723644356845708a239647998e5a80a731046538cbf04060b2c12987050d5a10d422b845119823ccc661404d809a)) (q (ReplayFast.packedGroup 6 0xd6c17b80b7180e2b4442b8d7513ce0dfc58f40b780ca403c17b8081045e45042d9806f097e14ea05ac049016614ac8168f0101022d6c1ad8b5d045e16444158a968167010400c866b154602cc5cb85f5256601ba059ca3710ae26e4058c3870679018e17882f7134d007e1b39141144900460b5847c800719c4335869b0ce6193c328835f000628ec91f80631866004473b826106fe187405e801f014602bc75889671d8d02be2ff8ccf0c0502b656b885713d902ae11085028153333c025400797ae001c586830b045e3df403788a90e5a1cbc79d8bd90f0a1f243a385b30c8e19ec5ee866d1172486c5a3807d1575001e5eb8381127e0df41bf8b47000e273a053c31107020dec63885d4814b167433980d10c7a096c18291af0bee0f92050c0250a05027e33b8012813b16bc00940998c3a344c3104097a01612cc80a85f91e1d01261ae8048812724444a2843d087639ca047c55b11f1012603781fb009102360378001011701bc045808d011e306c8d5867b0f823cec25f8bab0096290c1108f7d064213bc1c08b0c811f02342a7854d0116024c5d5804b011e08843308a3f0cf61f0479d8f7d07022c0a049c093011602541c391b30a220e141c091b105120d0a04ac4bf00dd024e2a7854d00de19dc04a8916811b01bc33b808d122e024c2a6854f012b12fc5d7409397ee14345ed408d80de0234276854d1836213a046c08d24ea290a047c287179102362d7806f011a023c28984bf0031023e5269279139902361c3808b80e2022c44d8bc0811701c4037850d0a26022c2ae8551067a12fc5d3408b927e153c19e84bf125d022616b8896810b0bc47c4408384ce326a040c66d230501fe624910f1ebd01de39587c3223e0c72015c02b248101c6000806e80d71494807406991fa3462031cc331179018600088b080ab16a44e0404f8ce6253a026c84104850126344852924361634443846320062bf400e8c88805717d442c85a10055010690d806e807f0bf475140378cf61f043e3871f005f1ac4013cedb04923d2a012c6330ce23164020402388024432007c2670079001e003823505e60a9c00781a30641003e79d874703423e62003c2350e421c8c395874b16fa0c82002c2f1044e1fac74f4001800215c40028325005e001c4d98016800f00042af802f001e001c00283930ae2175436a867121e6008c012837f03022a7c4d985d303aa151c2478d20804b003c00283930c7a43cc012818310790096000808e8047003c0008377000e157c00283930c7a15c419285d5157a19c401790f302c2149c0b18aad107a060c0ea8547091e491c1c489c712a20602007c001000e157c2b880050baa2af41c9863d064a1b54338802f21e617cc35081d501a6174c6b592c90b160232000c007000a0e4c31e85710baa1b54338802f21e646f401b83810002196491983c3173a034c199834101de0592000c007000a19c48798381157a00bc2b880010046182c247800e804700040028571064a19c445f4001800a19c487985710abe0e4c31e85d5005e151c0ea8797070e2ab40098005157a15c42af83930c7a43cc2ea854703aa1e5c19280070ce21b5401b838101a60e1c122883d01de03a406a802f237a2e74191802902e206441c585070c4a15fc02a85dd0046053c0008221189a43cc00283930c7a15c42ea854703aa0e0441e81710abe0e2c19280691e622c242ac8b168003012c03f800105360f0477887068047008c2dd8c98804701841108c4d09b2246403b4007800a0e4c31e85710baa2af436a8671005e43cc9378023004a151c2a181d501a603d40138c690ba6056c0a18125000d009e09392bf183e013c0ad85c10bba3262012c005004616742b8926f1c2215c40028325157a491c29387890abe1b543388025117e130c01340258cb2020a011c0230ae200142ea8671005e00942a381d506de174a012c005157a149c879802f0ae20c94011926f0abe0e4c31e86d50ce21e2492380250cb222fc261883d0306009c60f81270712007c18187bc804b00141c9863d0ae20c942ea8671005e43cc91981d50ba620f48c7808a8047157c00283930c7a15c419285d5157a19c487988af107a1e5c5c186a102b6050c09280070a863c4c2f7833f117d001e41f8a56800b001c002852905cd001e024800500c60b9c2b88527000e0334924863f065a0202003d0f300920014173804d005e15c404280070ca219cc34685432466428c29386030045001e8798005009a018c01785710d2e009406980ef000e0ec46b5813b1aad001e00290f300c6009406980e901de0224303883d0ae21a5c042806b06ee012401482e70a4e217c026857f1abe139c612847b01260a6415c865b09c6150449880190bfa102c3d8803f029e001c746820b1cdd00fe5ef89511b8e00fc63b8c3519de31941188c8e807f00fc0388c8b1a8e09ac6aa40938ae2357c047c02f07110216031808480d7018c03580858c9e184c044406b809215c4879804d000a46f41738527005e01ac6db8697027619442a18603010901fe03f89ca810b149c011c35f08ce18940b280ef0c6e0b6443380170b7a0064940802280d70124879800507020b9c2938063005e1a341718089107a0e1c3018ca5002501262b886990c2200bc32b8651246642842a18db1000a018c1738527010a0e0470680491b72) (ReplayFast.packedGroup 6 0x3cec2ce80a904423df42fb8cf30cea0c741908307022a010c045823700d201bc293805125320dfc43888810f9a07d48e94051809e010c03785270cea01a414c804d0f823cec2ce80a904420c8418e83071efa17dc21a808d00a2021c1bf88051ac9014633a859d015208dc0458cf311020e1c499404380a201bc67985f700850146027808d07661674054908521e217dc02687c11e76088418e8307064219d417e806f0a4e3aac0288ecd08ba095c71b8cf480a313cc46b404f80de01343e386b1009e483c7d4404f873e0e2c000804d0f921d3402886df070e3e0c4b7404d809e026436a867f011a18cc31188af1b46034c26180990cfe023402783f50daa000433d80910cc2197459c86331106013419f88aa8133013c33d867f011a197c33084d30ade02f45e7851913f6078a027c67b0cfe197c330804f17fa145c5e7404f812219fc58e867f011a18cc33b804f17fd02462d792750cf6198433f808d0cbe2984939867700260afc0008c1b070e154446f408b847232ec025407787760edc15381bb09a101d60378f7d063a19242ac854d243600045768b21070e19ec10a871a80c736ac056854d150d00fe110835300ee1894390803e80a319cc037800100a219fc56c8a2100ab1534512405180de00040458511101e166a011cf251dd60c62005cd19001617dc2ce806319263aec0278cf3086a171c0288cd909561f5c7508ebf249a1d8435f8023010e2f946ad40238bee018c75d84350b8e013c255800b19e61f5c7508ebf249a1d7c78c84070802167402a883300462182005c0630bee002c61840638bee1674409404f8bee16744098c1c80470c8c07b810d022237c47aa8e0a801717dc2ce8c9300a2336412d805519e610d433a9299206e18d402f8023062a002c41988810222041423e80991c1636b48ef8fa705321ea46ad403f813a36e2014c57513e5001e0ea81d7193d001600f8435007e001c5f98029000a19ac20b804916b6486c9598ad111ce2f5c3348f2b1b623564285838b0ac214043b98f828053001c024889d1f2200a2002c007007e001490d8ad0800b14a401f801f086a012433592b30c021b540038a6706122fcc3348b5b05ee2274002892b00c618ec795838b1ffe088402786d51256018c31d80d31e560b7c1c58d4f07ba246c7c1858f09ea1ee43a3406389862eaa027c66b18e60ae443a892b01de27ca002c01f14ce279c11e8227126e001201fc0490cd6007c21a852924364acc03388e510d602dc063804f00c600fc00f8dbd13d229a41848227000a01d483385bb127500fe024804f00c6486c2948067003e2b4c20e80cb007d013e335921b0a52019c6c0801f01222a5c56982f7083a013c065c50b1575024600f85292436019c435809116ba093c20e8e7b0a162d1a048c387243614a4033886b003e024420e824f05ee396a063ca5b16a62b1c5fa825905ee276c6ba837f163102de0248f9121d600a6014885a8123255c2ad8bd8809f0b7475240078b5e013c0038a4e809f024400f83f3009e02dc1179198816f0bdc048404f8122013c1c3855b11c1013e02783b300c6007c1f991410d5216d2027ca4f009e273a048c049003e2d1c51283f301fa0e046e28aec809f0bcc3b7839d0e8e3dc201dc55b1191007e01d801f009e024403740ad9b561c2a048c06518360dfc0488387015a12fc1108c1b016d02ee33d87c11e763df494d40b78cf61f0479d8f7d12061574582409195f20c2c37283871355013e01d801f00ca49d45eb855b070e255200fc01f009d00ee00f803b009f013c5cc407984be3b6a027c5a700dd00ee048803b00ca02dc00f8079044e0d4c87e8625009e2a8a03cc01300c601e40258f430176306c0fe820d1c3902ee02582210cf620643e086250e3e0a8c13a8b77009e005a03cc22719e6121487e8347103201e4312804f152d027613a8df280f3085433d403b812202dc1b080651372269c04e89e700c602ec67989e90cbe346c2e486af0f821f1c3e489eb1e761c443a6804722d208840dd90fd05f20c8413982cb007603741cd873f00f102ee4e2804b0aaa08840fe90fd0d5e2064627898a813b024400f809c816f007c03280b7002602ec065804b008e018c67980c713d617244f440c7844e031c06640cb817627b45908b5f05e6089c4ae8c0d0b3e333c8bd40bb844202ec4f68b2116be3df4179872d12ba1c8c3588027181902ee11080cb13323df439787c9134e018c05d867a819708840658aed019a00dc3308b18819b2bb417980170ce608340fe8ba08197088417880c7916a3df205bc9b9166602dc57c40bb841a07f205bc065003e2e64179830b0e6a2e5c6938bfb06a50246032801f01220e14492855b16f5024605b8091017603161c2805c81770df46288625012202ec1a98998817701bc60d867b0f823cec7be8221015b12fc025409193da0244628862506fa183c590409193da0bc456b80ad06961a6c0128cf3181a2ef44b1809116420e044ac40b7816e27b460482f10f1a09d43b7870d23ca02ec56b8843213249f460640bb86fa2c8418584db11523034939869a816f02dc3548728816f279c113835321fa18946288ad080cb019451b409580de14cc00b4065812a290a00fc0b300ca007c0248a24803f40b417b83b321f617e400f80b5870e1b7a032c0b3016a01940408f01201e))) (q (q (ReplayFast.packedGroup 6 0x1bc338800324ca12142bf83b3070a0df40fd92bf060238b46dd841103da01646b1405780023b2c1f9805680d301d433580270ce21a6c00c8ef900fe4994034841d0302046c6dd815b1d7501d6013806f000201d203fc66b00de00045fc86710d3619cc5668727180101d621a805080d3142c76840038ce6005c00140578a9a3022028c54d003d005e0128016800701bc33586710d3619cc028800300ae282c4bf8383002a28ba02bc06f0cd600045fc86710d36009c33980570b2a197418487b90f2a4192001c6730cd623ec4ff83870706000a028c06f000219ac013805100c71534536405180de000433580270ce6014402bc54d15ad0146335867110ae1a6a013c66b0ce619c402b80270d362964562885713b1009e02b802500de0144339800f002e0004338865d0cf61f043e3871f1e761ac403483810156009c7be806280d301bc012865d00ae19cc00780010cf61f1c3588edf1015017633d87c10f8e1c7c358802721fa23d2013c02712e5015e0378051000219cc338866b070e015c0128017001e140c1af8933097e0ac4301877880af01bc1c380010cd61742028c06f000219ac339867100a21a6c5fc8a59158a1c9c5f5405180de00040288b930ce6197402b867d0f82014403780010ce2065c02e8387003201a43b78a4280d309444ea40578ce6015c0cb838700ba46cc93c851080bb01440378673032e0e1c000865d086a007c33d87c11e76153c52190510465015e028806f00022eaa028c67300de06d402884bf022d01463398025036a294c55f800f0cba19f46a98ccd0f821f2439b874d00a22c441bf88f080a3278c0368943070e274a023c965215e470a012c38300e20144045838500ae009402e80470b7d009602880250b3a01fc25b839f18a201a403a407f80e2031203ac02500e9015e7a1802500a2022c03f807106e608ec20480571a990096028808b070a01c433b8025010e013462887c10c72284479d822121c60fc4183831d0dbd021e1be8051010e0282047c6630cbe023c760408780a2167c03f8071010d022e03883851265021e842837302f2441a03fc38500e219cc02e4051870a014203ac071079101a646688ee80a3014402687c70d62483c628405180e20bac1c7404f82d6120a023c677001602ba01ec06f00022fd42a68bce806b011c0288b51009e00f45a68069006a2d2a034ca2100a249d45a8404f80d2013c5a589a3008e0bf4178822b047a0d6c71e4069809e2d2c4d18b5124f22882027c03d169a011c027800b16a1013e023803d169a17d417e89a305e20d6c74b403d80d201d44d1803d144218940278b4b0c4e2d3c6dc859f008e19cc422803f009603043fc87e10cb603f41c08f3f052901d601e8a210c4e2d3c0278b4b0b8e011c1bf8aeb00a22d4402687c11e7602ac7be406980a22d4201ec05116a2197c0288b51007a192c2ca8b4f008e01343e08f3b1442013c5a585c71ada140a028c041008d00f601e88191126011c02687c11e7628841338f7d06fe2baa027ca21008e013c5a89279134601343df865f0b220dfc57585ed00de000417a404f9442011c02886251e560e9c027405180fe01441bf89a2808f01a45a6804713462a4c42b8a20808f0e1c487800f16a201a45a68047165e2a4c335806f10d600041278b4706fe49945a28aeb12f210740b98e02801f2a4c5108309008e01a45a68677001d01a60348b511526198c023867b0f7e1cc43e087371e76005c510830907ea0e2c6d98247118a09d48028aeb0da63a7c4d1406980de01a45a58a9314420c2403a89a321021e345a7827524f901d60348b4b0a662d3c5109099152501a603785f50cda4aca023c04716a240b4034404780d2005c0238221152643f4510406980d22d445a58a930cc619ec3df806f0002288417a830924f219344d18591012a2d32034c0691f0a2d32034cb4b1526411c510400f91522d2c2e38b510c06346c3e08f3b063a08842df8c310b1e2d3c313800f0b910146510804f8fd22baa005c6750016010c14c859d0622196c1d380a5014e01c418b82910cea0e9c7044043806a01bc02180011015010e1c0800a806b0dfc005c00b009e01343e08f3b006a010c1a18f7d070e089c8d94043809e01343e08f3b00a23df41138035070e0e140218fab0fdd010e034804280a300d41c3806f00a2000438d405180a2089c0274051809e00d40218387009a01d4028899680eb01343e08f3b070a01d2028c485042a0e1457540438086013c02687c11e76012c1108f7d160601bc2a680011609010e027804d0f823cec02582211efa167433a85590a9e0c7441b8b0d060e196c27084e312623d5c4cb4035809e01343e08f3b006a012c1108f7d025215643cc40358016013c02687c90e9a010c01a808d044e46cc1c191b11f060e2c1fa4035809e010c0058221010e022c453859d0442170c3f08409009a1f243a687c70d62014401a8227118e0e0c4878f8305ee0e2c2d18642806b15440378675009a1f0439b8f3b1efe067c0cd884921260e2c13a821f006a220460d88a1026a3e045a3408b8442089c3fa83830185021e2ad854d00de1f94034c21700dd0146038929c808701c4027804d0f823cec7be929c8017013c2ce80a9001633cc021805106ae0e044864051809a1f0479d822106ae3df4575855915d1010e027804d0f82) (ReplayFast.packedGroup 6 0x8445f08600805700446d885751e5614a43f68023000219ac2dd837f055636e401584c3240a1254515804e805700446d8837f00d614a42ba8f2b1e020124265835b11d5004601185291e021fb4000866b095600bc348802b00ce01ac2dd837f055600cc808929911aa130c1ad8010806712ac780866b0c7e02f4265849506b6013a015c0230d9a00cc000866b00563c2c146402b804614a401785770d9a28b4015802502cd00be01585290b1900ae29484ab0046236c2c480f3153a22b4359802980ce270a012c0230a523d743f64023804603d4011808900920c0a011c66b058a009415c8023004e14a443a40278aee00a2011c0ef06fe130c294802300ce012490d8533004a0ae491f84c5001202fc05e866b11320a5c7fa801e8047486c26284c30a521fb402480bd004a0ae4000866b0c020dfc342809b0c2a03040118f2507bd00962948387058a22b42bb8575004e02f41bf80250012486c25f84210aee1fb47808049000214dc051801d145a3c24006402781d2034a012d28b24360b143358435115a15d444c87ed009218c4639801f8126246c1ee88c111e610dc0414019803210ec6488c6718f230dc27d823080333a0c67b826b1d59005e6d885751e5607746dc882306da23aa00ac035001701bc000800a80270004002400b8a9a00160378005000645ec03780151642004c1c389ed17ba29b400f801715ae00646048037001500661f982ac802f00545908013070e27b45368017070a2d7a00bc2f3071a35f480d8e79076e303413a8c090e961ddc6dc40158702004e00185b1000a01ba007c22f0ed5002e26d8c0c8013003c0048b81001e004c0374009801600240158018802700042a68b96801f00240078383070a3ca400a8857002e0d64906806e801f003c03880b0801f003c0388012801f003c0388994802b236408c855100020192007c01500320024007802515ce357c1c0890b0aae154406480b2804b136c8f18b3b0e5a167c39186b11be635447af400f801219bc01280270f5a003c79d83071d3d009e11380191ebe01cc3128695071637b4465881715fd00960048311074e003c12a8f2a801f089c17787af0f6a1c3c3a68ce30716003a009c013003d005600a898314022a3c00c8227002e0e0454284db23c62aac3968723005d005e4768001123d0056004866b0032021400b88570fe2268400a8d75137e09341dc807b1185005e00480190cd6202450e80151aea10fc50783810772236403d8551003d004e2a689b4801f0024137824704f5002e020800980062e14037854d00022e62001c06f00260e1c0098001004a000c004800b183619ec00b800f0002009a00bc001152e2b644c5400f80020e040128c1b0cf61f243a68985133201f44d3400b8016005c2a68009004a003c001867b0f922b64025874d00fa261a00bc0090cc2198c2a68ab880170e04009400980260e0400b803f007601343e08f3b000200940258f7f06160144004801f13d6273c28c84eb1896002c4f44009804a013400b803b007e012c028830b0a9a275c004804313a9002602687c10f3a0024298911680a31f0479d91e280970004001871b15b200d42a68aec807f00ec00b804d0f823cec00080370096088401f8f7d0e3500de94c8036807701340008025000613542a680278a5a289200bc025013d004e0018017004a004c1c483a70d2a189402687c70d6200040138035007615447a589ce80773d2c4634027804e005c01280130712357c2b0800b009a1efc3b880010ab6153400f894b13f2255a013c001071e004c00b804d0f82000436f876f1015005e0cb8001071e005c012801307120144013803a80a349f41b683f48077004c00080250006306c33d87c11e7601440298ad90075014e54b85e5144901460008013004a000c0078ad9139d009e00b8503011e005c0128013000208842a6805d001d004e0008933004e004c3f38037898615ba013c08d004a00047d580fc8027004c0cb8001071d004e00088f5004a005c29985030442000487e86de800701bc00080131486004c013806f000600043358062800701bc0098027000219cc00181b50a9a299a001c65d0cd619c4012806f004e000c0098001142202d402a82210a9a00dc4bb40138006009c03780010ce619c4335865d0026014402980570702016402f82211421017e33c87c11e7615340564059897e27f202bc06f0002004c01280570cba43d43d7880b1dbe03f202bc06f00a6000c0098027000219c432e838706fe140c110854d0175014e0378013004e00043398053070e065c53e405380de014400980010ce606d459c80130ce601bc0288001036a2d8400980270a1a19cc03780510cba19c400081b500a6211c3e4874d0f7e1cc43e087371aa6015c1c08a3100da0e3479689f680af009c009806f00a219cc00081b514f9014e01280010a9a2d6a028c013004e01bc000805100a6004c339865d00ae0dfc1c3819707d208848828a8c80af014c009802700de00043398057175615642a682351389014e009806f000219cc029804b0442015e6a9823280a7004c03780270002014628c8050802719ac037800122f601bc25f806f0026000c00086710cd6193c5088603206e017c0298ef32021004e335806f000245ec03f866b0ce21a6c03a8019083a3be4013806f24ca01a402b8013116e)) (q (ReplayFast.packedGroup 4 0x3c04024800d000219ac2bf8009001e21ac2c4801b1dea3c148268601002e16dc1c08047173a28b400c9077002900661ee80b9003200f431389e08037003400286871e5636c42bb800f0b121fb4024866b0c0216dc076888b07120dac89d865a801f001403388b70d1600146d88577145a16244454007800a1fb408983d9012e36c2002d21b000e020400687ed0bf6000425f80050c4a3cac1c5899300920052002c005001e3d7c3d68f3b0036089c3b78dab0a9e2ad200dcf5f0f5a1e2c00d854f148d006e11590950a9e2922007c6410f5a1ebc79d8793003625ac007898e8037006c688854f1391006e4bd866712f9001e90d800700221fb4024800d0012006c7958bf10db6239c00f401ba436006c253866b155a0dac44c401b80123c048268011000e486c000866b0036007c12e8f3f24ed006e00480071e02413400882df003d001e780815d1e021fb4231900302ae03bc639801b003a008400381b300920034000866b242e24ac26580d3071217346a64007800219ac0038d6f00c100463f68f5d001a3d0c84290f1000219ac45685771e1228b40b38f0b10e5003601182b7004614a478087ed00561b340088db11e5607740008f090d6619ac01286f3209a15d4516802f14720e1c02482db05ca307c006402f805e016c0b3402f8482) (q (ReplayFast.packedGroup 3 0x22000c06f00020052001c0031351005e0018476802b000c2d8401180062ec2007c00314b1003600189d8800f000c58b40058a52003400286871dea001c33591c7006224ac516816707024afa006c007005a16244564007801e005433584ab000e236c0fc85891fce2a7443a80290b95001e00a80050d0e1fb4335858d0aee001c516913b021622dc2db865a800f003c2c68691000a1fb400686871dea005400486db00920bf400380110cd6059c345840d0b6e130c07681ab004e064448d83dd0172233c21d8de3194e32dc6358f9f197d003e0078015800a115c3f6400f9b6215dc795838b000e001434380110fda) (ReplayFast.packedGroup 2 0x1000a01ba000c001070a000400883810006002c00340038006002c007400380263df479d87470e5a1d8c391830b070212140c8806f001615fc25f8035070e00341798079054e01dc13a8017008a00e493e80030011004e00583870029004603780130a9e15340084015801e089c00640098882)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30184 : (runProg 6 (evenMask 217) (s30184,get4 s30184 0) p30184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h84 h90 h94 h104 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30184 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5315 u90 90),Z811,Z811⟩,⟨Z1741,(R Z5805 u107 107),Z1741,Z1741⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7322 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,(R Z5413 u90 90),Z1047,Z1047⟩,⟨Z1921,Z6782,Z1921,Z1921⟩,⟨Z3117,(R Z7628 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z415 65),(R Z4969 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),Z5530,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2210,Z6887,Z2210,Z2210⟩,Z3475⟩,⟨⟨Z638,Z5209,Z638,Z638⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5667 u106 106),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2461,(R Z7072 u28 28),Z2461,Z2461⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5342 u90 90) u106 106),Z864,Z864⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7442 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4650,Z294,Z294⟩,⟨Z1088,(R Z5445 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z7709,Z3320,Z3320⟩⟩,⟨⟨(R Z464 u12 12),(R Z4992 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5564,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u12 12),Z6906,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3530⟩,⟨⟨(R u46 Z667 46),Z5235,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u127 Z1588 127),Z5700,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2541 121),(R Z7118 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5364 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6737,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7514,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4924,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5468 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),Z6831,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3372,(R Z7763 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z575 76),(R Z5014 u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1379,Z5600,Z1379,Z1379⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,Z3611⟩,⟨⟨(R u7 Z719 7),Z5256,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5733,Z1637,Z1637⟩,⟨(R Z2610 u122 122),(R Z7170 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3859⟩⟩,⟨⟨⟨Z87,Z4494,Z87,Z87⟩,⟨(R Z967 u84 84),(R (R Z5385 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1862 104),Z6760,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3021 57),Z7587,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4944 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5495,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨(R u76 Z591 76),Z5040,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1447,Z5632,Z1447,Z1447⟩,⟨Z2401,(R Z7014 u52 52),Z2401,Z2401⟩,Z3651⟩,⟨⟨Z773,(R Z5281 u107 107),Z773,Z773⟩,⟨(R u65 Z1698 65),(R Z5769 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7241,Z2648,Z2648⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4268 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z821 1),(R Z5323 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨Z2735,(R Z7359 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z5423,Z1058,Z1058⟩,⟨(R u46 Z1933 46),Z6786,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7641 u52 52),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5540,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z6891 u28 28),Z2243,Z2243⟩,Z3503⟩,⟨⟨Z647,(R Z5213 u107 107),Z647,Z647⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5673 u107 107),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u104 Z2489 104),Z7082,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z876 20),(R Z5346 u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1794,Z6720,Z1794,Z1794⟩,⟨(R u56 Z2828 56),(R (R Z7451 u28 28) u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4666,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5449,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6808 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3325,Z7727,Z3325,Z3325⟩⟩,⟨⟨Z493,Z4996,Z493,Z493⟩,⟨Z1358,Z5570,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6924,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3564⟩,⟨⟨(R u94 Z681 94),Z5240,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u127 Z1594 127),(R Z5710 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2548 121),(R Z7126 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4442,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z919 20),(R Z5368 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,Z6744,Z1846,Z1846⟩,⟨(R u57 Z2941 57),(R Z7524 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4929,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5474 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),(R Z6837 u52 52),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3378,Z7773,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z579 76),(R Z5019 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1386,(R Z5610 u106 106),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z6978,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u7 Z725 7),Z5262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),(R (R Z5753 u106 106) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2625,Z7202,Z2625,Z2625⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4516 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z5392 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1873,Z6764,Z1873,Z1873⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4950 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1183 20),Z5510,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u46 Z2141 46),(R Z6861 u52 52),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3428⟩,⟨⟨(R u76 Z595 76),Z5052,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5643,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),Z7040,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3665⟩,⟨⟨(R Z780 u12 12),Z5287,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5775 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z7247,Z2660,Z2660⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5329 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z5839,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7412,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4598 u107 107),Z267,Z267⟩,⟨Z1072,Z5432,Z1072,Z1072⟩,⟨Z1957,Z6792,Z1957,Z1957⟩,⟨(R u127 Z3257 127),(R Z7690 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4982 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5545 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,Z3512⟩,⟨⟨Z652,Z5217,Z652,Z652⟩,⟨Z1558,(R Z5678 u107 107),Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z7096,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z880 20),(R Z5352 u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1816 u107 107),Z6727,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2851 u63 63),Z7490,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4686,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1113 94),Z5456,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2019 71),Z6812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,(R (R Z7739 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z518 u12 12),(R Z5003 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5589 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),(R Z6936 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3572⟩,⟨⟨(R u94 Z695 94),Z5245,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1600,(R Z5715 u106 106),Z1600,Z1600⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7143 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4473 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R (R Z5375 u90 90) u106 106),Z928,Z928⟩,⟨(R u104 Z1850 104),Z6749,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2956 121),Z7548,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4933,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5482,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6841 u28 28),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3385,(R Z7828 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z583 76),(R Z5027 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1391,(R Z5615 u106 106),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6988,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),(R Z5270 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R (R Z5757 u106 106) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),Z7216,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4535,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5398 u90 90),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1897,Z6772,Z1897,Z1897⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7596 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4956 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5516,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2151,Z6870,Z2151,Z2151⟩,Z3445⟩,⟨⟨Z599,(R Z5197 u90 90),Z599,Z599⟩,⟨(R u94 Z1478 94),(R Z5654 u107 107),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 Z2430 127),Z7054,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3716⟩,⟨⟨(R u76 Z791 76),Z5293,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1724,(R Z5789 u107 107),Z1724,Z1724⟩,⟨Z2664,(R (R Z7255 u28 28) u52 52),Z2664,Z2664⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4298 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5334 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5864,Z1767,Z1767⟩,⟨Z2764,(R Z7421 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z272,(R Z4614 u107 107),Z272,Z272⟩,⟨Z1076,Z5436,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7696 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z450,Z4986,Z450,Z450⟩,⟨(R Z1282 u90 90),(R Z5551 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6900,Z2256,Z2256⟩,Z3522⟩,⟨⟨Z657,Z5227,Z657,Z657⟩,⟨(R Z1578 u63 63),Z5685,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2524 57),Z7103,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4394,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5356 u90 90),Z909,Z909⟩,⟨Z1822,Z6731,Z1822,Z1822⟩,⟨(R u127 Z2866 127),(R Z7499 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R (R Z5464 u106 106) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2057 104),(R Z6819 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z531,Z5007,Z531,Z531⟩,⟨Z1373,Z5593,Z1373,Z1373⟩,⟨Z2310,Z6948,Z2310,Z2310⟩,Z3593⟩,⟨⟨(R u7 Z710 7),Z5250,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5727,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z7155,Z2596,Z2596⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4486,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5380 u90 90) u106 106),Z958,Z958⟩,⟨(R u104 Z1857 104),(R Z6754 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),Z7580,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4940 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3412⟩,⟨⟨(R u76 Z587 76),Z5034,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1427,Z5625,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6998 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3642⟩,⟨⟨(R u71 Z748 71),(R Z5275 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5763 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z7224,Z2644,Z2644⟩,Z3955⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4560 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1030,(R Z5404 u90 90),Z1030,Z1030⟩,⟨Z1905,Z6778,Z1905,Z1905⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7610 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4961,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1202 56),Z5524,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2196,(R Z6881 u52 52),Z2196,Z2196⟩,Z3469⟩,⟨⟨Z625,(R Z5201 u90 90),Z625,Z625⟩,⟨Z1487,(R (R Z5663 u106 106) u107 107),Z1487,Z1487⟩,⟨(R u127 Z2441 127),Z7061,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3729⟩,⟨⟨(R u76 Z802 76),Z5301,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1735,(R Z5794 u107 107),Z1735,Z1735⟩,⟨Z2700,(R Z7297 u28 28),Z2700,Z2700⟩,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4254 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5317 u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5812 u107 107),Z1744,Z1744⟩,⟨(R (R Z2717 u84 84) u120 120),Z7325,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5418,Z1049,Z1049⟩,⟨Z1923,(R Z6783 u28 28),Z1923,Z1923⟩,⟨(R (R Z3118 u122 122) u128 128),Z7629,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4971,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5532 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2212,Z6888,Z2212,Z2212⟩,Z3498⟩,⟨⟨Z641,Z5210,Z641,Z641⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5668 u106 106),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u46 Z2467 46),Z7074,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,(R (R Z5343 u90 90) u107 107),Z869,Z869⟩,⟨Z1789,Z6717,Z1789,Z1789⟩,⟨(R Z2771 u125 125),(R Z7445 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,Z4654,Z295,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z5446,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z6804 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7714,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R Z4993 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨(R Z2268 u12 12),Z6918,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3531⟩,⟨⟨(R u46 Z670 46),(R Z5237 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u127 Z1589 127),Z5703,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2542 121),Z7120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4430 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z5365 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6738 u28 28),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7515,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4925,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5469 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2071 104),Z6832,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3373,(R (R Z7764 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z576 76),(R Z5015 u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z6965,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5258 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1643 94),Z5734,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7189,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨(R Z968 u84 84),(R (R Z5386 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1863 104),Z6761,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4945 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5501,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424⟩,⟨⟨(R u76 Z592 76),Z5042,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,Z5633,Z1461,Z1461⟩,⟨Z2402,(R Z7020 u52 52),Z2402,Z2402⟩,Z3656⟩,⟨⟨Z774,(R Z5283 u107 107),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5770 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7244,Z2649,Z2649⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4270 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5325 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u106 106),Z5830,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7360 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z5424,Z1064,Z1064⟩,⟨(R u46 Z1942 46),Z6787,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u127 Z3254 127),(R Z7643 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5542 u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z6892,Z2244,Z2244⟩,Z3505⟩,⟨⟨Z649,Z5214,Z649,Z649⟩,⟨Z1553,(R Z5674 u107 107),Z1553,Z1553⟩,⟨(R u104 Z2498 104),Z7083,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z5347 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1813 u107 107),(R Z6721 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2831 56),(R Z7466 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4668,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),Z5450,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6809,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3326,(R Z7728 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),Z4997,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1361,Z5579,Z1361,Z1361⟩,⟨(R u76 Z2288 76),Z6925,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3566⟩,⟨⟨(R u94 Z684 94),Z5241,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u127 Z1595 127),(R Z5711 u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2550 121),(R Z7130 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4450,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z921 20),(R Z5371 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1847,Z6745,Z1847,Z1847⟩,⟨(R u57 Z2946 57),(R Z7527 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4930,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5477 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6838,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3380,(R Z7801 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z580 76),(R Z5021 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1388,(R Z5611 u106 106),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6982 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3617⟩,⟨⟨(R u71 Z733 71),Z5266,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5754 u106 106) u107 107),Z1659,Z1659⟩,⟨Z2632,Z7203,Z2632,Z2632⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),(R Z5393 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1874,Z6768,Z1874,Z1874⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7593 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4953,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1186 56),(R Z5511 u106 106),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u46 Z2143 46),Z6865,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3430⟩,⟨⟨(R u76 Z596 76),(R Z5193 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u94 Z1474 94),Z5645,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2426 u63 63),Z7042,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3666⟩,⟨⟨(R Z783 u12 12),Z5288,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,(R Z5777 u106 106),Z1706,Z1706⟩,⟨Z2661,(R Z7249 u28 28),Z2661,Z2661⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4280 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5330 u90 90) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u106 106),Z5841,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z268,(R Z4602 u107 107),Z268,Z268⟩,⟨Z1073,(R Z5433 u106 106),Z1073,Z1073⟩,⟨(R u104 Z1963 104),Z6793,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7693 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,Z4983,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5546 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,Z3517⟩,⟨⟨Z653,Z5218,Z653,Z653⟩,⟨Z1565,Z5680,Z1565,Z1565⟩,⟨(R u57 Z2512 57),(R Z7097 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z881,(R (R Z5353 u90 90) u106 106),Z881,Z881⟩,⟨(R Z1817 u107 107),Z6728,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2862 127),(R Z7491 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4688,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6814,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7745 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z519,Z5004,Z519,Z519⟩,⟨Z1368,Z5590,Z1368,Z1368⟩,⟨(R u46 Z2302 46),Z6938,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3579⟩,⟨⟨(R Z700 u110 110),Z5247,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,(R Z5717 u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7149,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4474 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R (R Z5376 u90 90) u106 106),Z943,Z943⟩,⟨(R u104 Z1851 104),Z6750,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2957 121),(R Z7550 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4937 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5483,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z6842 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R Z7830 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z584 76),Z5029,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1392,(R Z5617 u107 107),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6989,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R Z5271 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5759 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7217 u28 28),Z2640,Z2640⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5399 u90 90),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1899,Z6773,Z1899,Z1899⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7605,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4957 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u56 Z1197 56),Z5521,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2154 46),Z6878,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3446⟩,⟨⟨Z609,(R (R Z5198 u90 90) u106 106),Z609,Z609⟩,⟨(R u94 Z1481 94),Z5656,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2431,Z7055,Z2431,Z2431⟩,Z3724⟩,⟨⟨(R u76 Z796 76),Z5294,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1726,(R Z5790 u107 107),Z1726,Z1726⟩,⟨Z2665,Z7275,Z2665,Z2665⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4300 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5338 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R Z4616 u107 107),Z289,Z289⟩,⟨Z1077,Z5438,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7703 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z459,Z4987,Z459,Z459⟩,⟨Z1296,(R Z5552 u107 107),Z1296,Z1296⟩,⟨Z2259,Z6903,Z2259,Z2259⟩,Z3524⟩,⟨⟨(R u46 Z659 46),Z5228,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1579 u63 63),Z5687,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2525 57),Z7104,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4403,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5359 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,Z6732,Z1827,Z1827⟩,⟨(R u127 Z2868 127),Z7508,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4714,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5465 u106 106),Z1129,Z1129⟩,⟨(R u104 Z2058 104),Z6823,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3353,(R (R Z7752 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),Z5010,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,Z5594,Z1375,Z1375⟩,⟨Z2332,Z6955,Z2332,Z2332⟩,Z3594⟩,⟨⟨(R u7 Z713 7),Z5251,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5728,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z7156 u52 52),Z2602,Z2602⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R (R Z5382 u90 90) u107 107),Z961,Z961⟩,⟨Z1858,Z6756,Z1858,Z1858⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7581,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4941 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5489,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6848,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413⟩,⟨⟨(R u76 Z588 76),Z5036,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),Z5626,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R Z5277 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5764 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7227,Z2645,Z2645⟩,Z4074⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4562 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,(R Z5406 u90 90),Z1032,Z1032⟩,⟨Z1914,Z6779,Z1914,Z1914⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7614,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4962,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5525,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3470⟩,⟨⟨Z629,(R Z5202 u90 90),Z629,Z629⟩,⟨(R Z1499 u125 125),(R Z5664 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),(R Z7066 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3730⟩,⟨⟨(R u76 Z803 76),Z5303,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1736,(R Z5796 u107 107),Z1736,Z1736⟩,⟨Z2706,Z7299,Z2706,Z2706⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4260 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5319 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5817,Z1750,Z1750⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7343 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5419,Z1053,Z1053⟩,⟨Z1924,Z6784,Z1924,Z1924⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7630 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4972,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5534,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2213,Z6889,Z2213,Z2213⟩,Z3500⟩,⟨⟨Z644,Z5211,Z644,Z644⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5670 u106 106),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u104 Z2485 104),Z7075,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4330 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5344 u90 90),Z873,Z873⟩,⟨Z1790,Z6718,Z1790,Z1790⟩,⟨Z2825,(R Z7446 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z296,Z4655,Z296,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z5447,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6806,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3323,(R Z7716 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z477 76),Z4994,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨Z2285,Z6919,Z2285,Z2285⟩,Z3534⟩,⟨⟨Z679,(R Z5238 u107 107),Z679,Z679⟩,⟨Z1591,(R (R Z5708 u106 106) u107 107),Z1591,Z1591⟩,⟨(R u121 Z2544 121),Z7121,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4432 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5366 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6739,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7518,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4926,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5471 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2074 104),Z6833,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3375,(R (R Z7766 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z577 76),(R Z5016 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,(R (R Z5608 u106 106) u107 107),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z6968,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1644 94),Z5736,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7191,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5390 u90 90),Z969,Z969⟩,⟨Z1868,(R Z6762 u52 52),Z1868,Z1868⟩,⟨(R u57 Z3032 57),(R Z7589 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4946 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,Z5504,Z1177,Z1177⟩,⟨(R (R Z2131 u106 106) u107 107),Z6857,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3425⟩,⟨⟨(R u76 Z593 76),Z5045,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5634,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,(R Z7032 u52 52),Z2423,Z2423⟩,Z3661⟩,⟨⟨Z778,Z5285,Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5772 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7245,Z2651,Z2651⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4274 u90 90) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5327 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z5833,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7398,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z5425,Z1067,Z1067⟩,⟨(R u104 Z1951 104),Z6790,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3255 127),(R (R Z7650 u28 28) u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4980,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5543 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,Z3509⟩,⟨⟨Z650,Z5215,Z650,Z650⟩,⟨Z1554,(R Z5675 u107 107),Z1554,Z1554⟩,⟨(R (R Z2503 u110 110) u128 128),Z7084,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z878 20),(R Z5348 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1814,Z6724,Z1814,Z1814⟩,⟨(R u56 Z2832 56),(R Z7472 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4674,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3327,Z7729,Z3327,Z3327⟩⟩,⟨⟨(R Z515 u12 12),Z5000,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),Z5582,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6932,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3568⟩,⟨⟨(R u94 Z686 94),Z5242,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u127 Z1597 127),(R Z5712 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2551 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1848,(R Z6746 u52 52),Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7529 u28 28) u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4931,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5479 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6839 u28 28),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3382,(R Z7813 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z581 76),(R Z5022 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1389,(R Z5612 u106 106),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6984,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),(R (R Z5268 u106 106) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R Z5755 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4530,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z982 20),(R Z5395 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,(R Z6769 u28 28),Z1893,Z1893⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4954,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1187 20),Z5513,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u46 Z2147 46),Z6866,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3441⟩,⟨⟨(R u76 Z597 76),(R Z5194 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u94 Z1475 94),Z5648,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2427 u63 63),Z7045,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3670⟩,⟨⟨(R Z784 u12 12),Z5290,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,(R Z5781 u106 106),Z1712,Z1712⟩,⟨Z2662,(R Z7250 u28 28),Z2662,Z2662⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4286 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5332 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z5845,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2758,Z7415,Z2758,Z2758⟩⟩,⟨⟨Z269,(R Z4603 u107 107),Z269,Z269⟩,⟨Z1074,(R Z5434 u107 107),Z1074,Z1074⟩,⟨(R (R Z1975 u110 110) u118 118),Z6794,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7694 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4984,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5547 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z6898,Z2253,Z2253⟩,Z3519⟩,⟨⟨Z654,Z5223,Z654,Z654⟩,⟨Z1574,Z5681,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z7099,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4382 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R (R Z5354 u90 90) u107 107),Z882,Z882⟩,⟨Z1818,(R Z6729 u52 52),Z1818,Z1818⟩,⟨Z2863,Z7494,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),Z4695,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1116 94),Z5458,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2022 71),(R Z6816 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7748 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z522 76),Z5005,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨(R u46 Z2304 46),Z6939,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3589⟩,⟨⟨Z705,(R Z5248 u106 106),Z705,Z705⟩,⟨Z1614,(R Z5718 u107 107),Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7150 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4478 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R (R Z5377 u90 90) u106 106),Z954,Z954⟩,⟨(R u104 Z1855 104),Z6751,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2961 121),(R Z7568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4938 u90 90),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5484,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z6844 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7832 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z585 76),Z5030,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1393,(R Z5618 u107 107),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6990 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R Z5272 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5761 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,Z7219,Z2642,Z2642⟩,Z3907⟩⟩,⟨⟨⟨Z141,(R (R Z4554 u106 106) u107 107),Z141,Z141⟩,⟨Z1023,(R Z5401 u90 90),Z1023,Z1023⟩,⟨Z1902,Z6775,Z1902,Z1902⟩,⟨(R u121 Z3059 121),Z7608,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4958,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u56 Z1198 56),(R Z5522 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2191,(R Z6879 u52 52),Z2191,Z2191⟩,Z3447⟩,⟨⟨Z620,(R (R Z5199 u90 90) u107 107),Z620,Z620⟩,⟨Z1484,Z5657,Z1484,Z1484⟩,⟨(R u127 Z2435 127),(R Z7058 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3725⟩,⟨⟨(R u76 Z797 76),Z5296,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R Z5791 u107 107),Z1729,Z1729⟩,⟨Z2694,Z7293,Z2694,Z2694⟩,(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4306 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5340 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6714,Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),Z7436,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4628,Z292,Z292⟩,⟨Z1079,Z5439,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),Z4989,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5559,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z6904,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3525⟩,⟨⟨Z663,Z5229,Z663,Z663⟩,⟨(R u127 Z1583 127),Z5691,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2535 121),(R Z7105 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4414,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨(R u127 Z2869 127),(R Z7512 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4921 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5466 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2061 104),(R Z6829 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3355,(R Z7756 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5012 u106 106) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1376,Z5596,Z1376,Z1376⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,Z3606⟩,⟨⟨(R u7 Z714 7),Z5252,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1633 94),Z5730,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7161 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z5383 u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1860,Z6757,Z1860,Z1860⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4942 u90 90) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5490,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6849,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3415⟩,⟨⟨(R u76 Z589 76),Z5037,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),Z5627,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7002,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R Z5278 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5766 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z7238 u28 28),Z2646,Z2646⟩,Z4078⟩⟩,⟨⟨⟨Z194,(R Z4564 u106 106),Z194,Z194⟩,⟨Z1044,(R Z5408 u90 90),Z1044,Z1044⟩,⟨Z1919,Z6780,Z1919,Z1919⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7616 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4967,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5526,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2204,Z6885,Z2204,Z2204⟩,Z3471⟩,⟨⟨Z632,(R Z5203 u90 90),Z632,Z632⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5665 u106 106),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2449 u107 107),Z7068,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3742⟩,⟨⟨Z804,Z5305,Z804,Z804⟩,⟨Z1737,(R Z5797 u107 107),Z1737,Z1737⟩,⟨(R Z2713 u120 120),Z7300,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4266 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),(R Z5320 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1754,Z5823,Z1754,Z1754⟩,⟨Z2719,(R Z7355 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4584 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R Z5421 u106 106),Z1056,Z1056⟩,⟨Z1931,Z6785,Z1931,Z1931⟩,⟨(R (R Z3120 u122 122) u128 128),Z7639,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4975,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5535,Z1235,Z1235⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,Z3501⟩,⟨⟨Z646,(R Z5212 u106 106),Z646,Z646⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5672 u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2487,(R Z7080 u52 52),Z2487,Z2487⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4334 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z875 20),(R Z5345 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1791,Z6719,Z1791,Z1791⟩,⟨(R u56 Z2826 56),(R Z7450 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z297,Z4658,Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),Z5448,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6807,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3324,Z7717,Z3324,Z3324⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4995,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1355,Z5568,Z1355,Z1355⟩,⟨(R u76 Z2286 76),(R Z6922 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3563⟩,⟨⟨Z680,Z5239,Z680,Z680⟩,⟨(R u127 Z1592 127),(R Z5709 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2547 121),Z7124,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5367 u90 90),Z917,Z917⟩,⟨(R u104 Z1845 104),Z6741,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2939 57),(R Z7520 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4927 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5473 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6835,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3376,(R (R Z7768 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z578 76),(R Z5017 u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1385,(R Z5609 u106 106),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6969 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z5745,Z1649,Z1649⟩,⟨Z2613,(R Z7200 u52 52),Z2613,Z2613⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4514 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z5391 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,Z6763,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4947 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5509,Z1182,Z1182⟩,⟨(R u46 Z2137 46),Z6860,(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z3427⟩,⟨⟨(R u76 Z594 76),Z5049,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5636,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2424 u63 63),(R Z7036 u52 52),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3663⟩,⟨⟨(R Z779 u12 12),Z5286,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5774 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7246 u52 52),Z2656,Z2656⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4276 u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5328 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5838,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),Z7400,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4596 u107 107),Z247,Z247⟩,⟨Z1070,Z5431,Z1070,Z1070⟩,⟨(R u104 Z1954 104),(R Z6791 u52 52),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3256 127),(R Z7689 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4981 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5544 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z6894,Z2247,Z2247⟩,Z3510⟩,⟨⟨Z651,Z5216,Z651,Z651⟩,⟨Z1556,(R Z5676 u107 107),Z1556,Z1556⟩,⟨Z2507,Z7092,Z2507,Z2507⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z879 20),(R Z5350 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1815 u107 107),Z6725,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2838,(R Z7488 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),Z4678,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1110 94),(R Z5454 u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2018 71),Z6811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z7732 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z517 u12 12),(R Z5002 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5588 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6933,Z2295,Z2295⟩,Z3570⟩,⟨⟨(R u94 Z692 94),Z5243,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u127 Z1598 127),(R Z5713 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2560,Z7138,Z2560,Z2560⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z926 20),(R (R Z5374 u90 90) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1849 104),Z6748,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2955 121),Z7539,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4932,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5481,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6840 u28 28),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3384,(R Z7815 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z582 76),(R Z5023 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1390,(R Z5613 u106 106),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6985,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R Z5269 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z5756 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z7205 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4534,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5397 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1894,Z6771,Z1894,Z1894⟩,⟨(R u121 Z3048 121),(R (R Z7595 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4955,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u20 Z1193 20),Z5514,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u46 Z2149 46),(R Z6867 u52 52),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3443⟩,⟨⟨(R u76 Z598 76),(R Z5195 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u94 Z1476 94),(R Z5653 u106 106),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2429,Z7046,Z2429,Z2429⟩,Z3703⟩,⟨⟨Z788,Z5292,Z788,Z788⟩,⟨Z1723,(R Z5784 u106 106),Z1723,Z1723⟩,⟨Z2663,(R Z7254 u28 28),Z2663,Z2663⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4294 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5333 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨Z2761,Z7416,Z2761,Z2761⟩⟩,⟨⟨Z270,(R Z4604 u107 107),Z270,Z270⟩,⟨Z1075,Z5435,Z1075,Z1075⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7695 u28 28) u52 52),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z446,Z4985,Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z5549 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6899 u52 52),Z2254,Z2254⟩,Z3521⟩,⟨⟨(R u46 Z656 46),(R Z5225 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1577 u63 63),Z5682,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2521 57),Z7100,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3787⟩⟩,⟨⟨⟨Z35,(R Z4384 u106 106),Z35,Z35⟩,⟨Z897,(R Z5355 u90 90),Z897,Z897⟩,⟨Z1820,Z6730,Z1820,Z1820⟩,⟨(R u127 Z2865 127),Z7497,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1119 94),Z5459,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2023 71),Z6818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z525 76),Z5006,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z5592,Z1372,Z1372⟩,⟨Z2306,Z6946,Z2306,Z2306⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R Z5249 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5726,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z7152,Z2589,Z2589⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4480 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,(R (R Z5378 u90 90) u106 106),Z956,Z956⟩,⟨(R u104 Z1856 104),Z6753,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4939 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5486,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z6845 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3390,(R Z7852 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),Z5031,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),(R Z5619 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6994 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3641⟩,⟨⟨(R u71 Z746 71),(R Z5273 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5762 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2643,Z7223,Z2643,Z2643⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4556 u106 106) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1025,(R Z5403 u90 90),Z1025,Z1025⟩,⟨Z1903,(R Z6777 u52 52),Z1903,Z1903⟩,⟨Z3071,Z7609,Z3071,Z3071⟩⟩,⟨⟨Z387,Z4959,Z387,Z387⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5523 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2194,Z6880,Z2194,Z2194⟩,Z3449⟩,⟨⟨Z621,(R Z5200 u90 90),Z621,Z621⟩,⟨Z1485,Z5661,Z1485,Z1485⟩,⟨(R u127 Z2437 127),Z7060,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3727⟩,⟨⟨Z799,Z5298,Z799,Z799⟩,⟨Z1734,(R Z5792 u107 107),Z1734,Z1734⟩,⟨Z2695,Z7294,Z2695,Z2695⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4308 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5341 u90 90),Z859,Z859⟩,⟨Z1787,Z6715,Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),Z7437,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z293,Z4631,Z293,Z293⟩,⟨Z1082,(R Z5444 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z4991,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5560,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u12 12),Z6905,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3528⟩,⟨⟨(R u46 Z665 46),Z5231,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u127 Z1586 127),Z5696,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2538 121),Z7107,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z5363 u90 90) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6735,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2874 u120 120),Z7513,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4922,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5467 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2067 104),Z6830,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3359,(R (R Z7757 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z574 76),(R Z5013 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1378,(R Z5598 u106 106),Z1378,Z1378⟩,⟨Z2336,Z6963,Z2336,Z2336⟩,Z3609⟩,⟨⟨(R u7 Z716 7),Z5254,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1635 94),Z5732,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7168 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5384 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1861 104),Z6758,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z3020 57),(R Z7586 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4943 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5492,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2105,Z6850,Z2105,Z2105⟩,Z3417⟩,⟨⟨(R u76 Z590 76),Z5038,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5630,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2370 46),Z7006,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3647⟩,⟨⟨Z758,(R Z5279 u107 107),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5768 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7240,Z2647,Z2647⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4566 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5410 u90 90),Z1046,Z1046⟩,⟨Z1920,Z6781,Z1920,Z1920⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7627,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4968,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5528,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,Z3472⟩,⟨⟨Z635,(R Z5206 u90 90),Z635,Z635⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5666 u106 106),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2454,Z7069,Z2454,Z2454⟩,Z3750⟩,⟨⟨Z808,Z5308,Z808,Z808⟩,⟨Z1739,(R Z5800 u107 107),Z1739,Z1739⟩,⟨(R (R Z2714 u84 84) u120 120),Z7313,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30184 ok30184)
