import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s21547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371900864724097204300) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 891795194289324054) (lf 1417261) (lf 1417261)) (lf 1728663) (lf 3178833)) (node (node (lf 83572078723204) (lf 7305586267904576503816) (lf 83572078723204) (lf 83572078723204)) (node (lf 1499191) (lf 882802288551657504) (lf 1499191) (lf 1499191)) (lf 123710025212113) (lf 83571943833624)) (node (node (lf 1812127763) (lf 7305793433487435923464) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 8191291208715307974694) (lf 5033730115) (lf 5033730115)) (lf 206716307161204) (lf 4832264232)) (node (node (lf 120958896734348) (lf 6124994653782087483412) (lf 120958896734348) (lf 120958896734348)) (lf 112713566560397) (lf 3227927) (lf 100060390408244))) (node (node (node (lf 1597573) (lf 1144034160576233562) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 7231889371298733047830) (lf 97318390243469) (lf 97318390243469)) (lf 12765561280206010400794) (lf 3318163)) (node (node (lf 13758505101) (lf 765686706262507528) (lf 13758505101) (lf 13758505101)) (node (lf 106115288719513) (lf 936857579513495584) (lf 106115288719513) (lf 106115288719513)) (lf 1949898) (lf 123154362794024)) (node (node (lf 10268876947) (lf 6493920523659648335884) (lf 10268876947) (lf 10268876947)) (node (lf 11953868503918762827780) (lf 8781532981377116962864) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 140203773386943) (lf 1008911876090232872)) (node (node (lf 14966841503) (lf 7674584206371291693076) (lf 14966841503) (lf 14966841503)) (lf 6375989319) (lf 3227941) (lf 1144030862041055284))) (node (node (node (lf 2483134469) (lf 6124949611188743929864) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 7674728322658879438870) (lf 11879702699) (lf 11879702699)) (lf 15101305051) (lf 3252619)) (node (node (lf 1433745) (lf 6494001586253917896712) (lf 1433745) (lf 1433745)) (node (lf 4362592303) (lf 891813892295540772) (lf 4362592303) (lf 4362592303)) (lf 2105583) (lf 119855827861576)) (node (node (lf 12282224791) (lf 8781325796003048243212) (lf 12282224791) (lf 12282224791)) (node (lf 40136939708425) (lf 1071965575314260038) (lf 40136939708425) (lf 40136939708425)) (lf 3260675) (lf 139646433427496)) (node (node (lf 29139809902627) (lf 882806691967041556) (lf 29139809902627) (lf 29139809902627)) (lf 101553310987325458780586000) (lf 3522869) (lf 981884782378696758))) (node (node (node (lf 73735) (lf 828743704423596040) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 8191210137324945391642) (lf 11879702701) (lf 11879702701)) (lf 17114603743) (lf 3539325)) (node (node (lf 3288473609) (lf 7305703361494888349704) (lf 3288473609) (lf 3288473609)) (node (lf 9371810785588483047582) (lf 855785095410728998) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1728691) (lf 83567715975192)) (node (node (lf 1269787) (lf 7674593209172499939340) (lf 1269787) (lf 1269787)) (lf 8043708269824413548682) (lf 3260685) (lf 9371810775139363586092)) (node (node (lf 88859811084653856798556166) (lf 7674755343157132083220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1794259) (lf 3211591) (lf 9371900858127027437632)))) (node (node (node (node (lf 548869) (lf 1008918474770874444) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 6493992586751244533782) (lf 24741897609229) (lf 24741897609229)) (lf 2023623) (lf 3342673)) (node (node (lf 352267) (lf 8781325793804024987656) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 107764488110112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305041) (lf 981868290710913048)) (node (node (lf 10403094675) (lf 8781532959386884407304) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 882806693443436586) (lf 13356277955) (lf 13356277955)) (lf 2105565) (lf 8053489704)) (node (node (lf 6375612447) (lf 7305586274501646270484) (lf 6375612447) (lf 6375612447)) (lf 121509793800333) (lf 3424537) (lf 918839882200645684))) (node (node (node (lf 1204363) (lf 666607519493423112) (lf 1204363) (lf 1204363)) (node (lf 846773498580123788) (lf 7305703369191469744150) (lf 846773498580123788) (lf 846773498580123788)) (lf 120410684874907) (lf 3490145)) (node (node (lf 7527046280383705464964) (lf 882780298318970888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886417560) (lf 828753601907441700) (lf 12886417560) (lf 12886417560)) (lf 7315497005) (lf 94567060275244)) (node (node (lf 14295408773) (lf 7453151215494289850380) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 891817192172601406) (lf 117111747289221) (lf 117111747289221)) (lf 2105599) (lf 8053653544)) (node (node (lf 10625756950164884619280) (lf 7305658332095684329492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14027448519) (lf 3227943) (lf 1144037459110920244))) (node (node (node (lf 4630814725) (lf 7231754255613330292744) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 8191246163922941165590) (lf 12819226795) (lf 12819226795)) (lf 15101305045) (lf 3449251)) (node (node (lf 1433735) (lf 7305658325498614562824) (lf 1433735) (lf 1433735)) (node (lf 69823216672815) (lf 7305793448880598712356) (lf 69823216672815) (lf 69823216672815)) (lf 2105553) (lf 139647037456456)) (node (node (lf 13745439023113) (lf 101164465258508) (lf 13745439023113) (lf 13745439023113)) (node (lf 1477224663142137864) (lf 7305793463174249873470) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3449251) (lf 954857684640104492)) (node (node (lf 11611185315) (lf 999900282278887444) (lf 11611185315) (lf 11611185315)) (lf 15101206733) (lf 3359035) (lf 100063612026934))) (node (node (node (lf 1122439) (lf 7453151213295266594824) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 101166075904032) (lf 864788446912544912) (lf 864788446912544912)) (lf 14967070879) (lf 3441023)) (node (node (lf 5436219409) (lf 855785093397463048) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028272) (lf 936849888703545382) (lf 175926223028272) (lf 175926223028272)) (lf 958517) (lf 1143997876692123672)) (node (node (lf 14698111123) (lf 855785093665898508) (lf 14698111123) (lf 14698111123)) (lf 42336231399437) (lf 3211535) (lf 9371864818334892130348)) (node (node (lf 100067236438150) (lf 828747003898052630) (lf 100067236438150) (lf 100067236438150)) (lf 12544308438262509879364) (lf 3342663) (lf 1008911877701107776)))) (node (node (node (node (lf 548875) (lf 981901275053113428) (lf 548875) (lf 548875)) (node (lf 59926672416805) (lf 7674584207470803320854) (lf 59926672416805) (lf 59926672416805)) (lf 1843413) (lf 3490133)) (node (node (lf 1400971) (lf 7231817306008113594376) (lf 1400971) (lf 1400971)) (node (lf 105015642841239) (lf 130854232637472) (lf 105015642841239) (lf 105015642841239)) (lf 6913024035) (lf 1143997877296545816)) (node (node (lf 12013723795) (lf 8781541966586139164680) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 891813893100847152) (lf 14161633475) (lf 14161633475)) (lf 2089087) (lf 981884780365135912)) (node (node (lf 4228112407) (lf 8191048004439824875540) (lf 4228112407) (lf 4228112407)) (lf 1695823) (lf 3277083) (lf 105561169854516))) (node (node (node (lf 1597587) (lf 936830094205911060) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 882806692101259286) (lf 3288719399) (lf 3288719399)) (lf 990912328639266970) (lf 3162479)) (node (node (lf 385035) (lf 999873890375434248) (lf 385035) (lf 385035)) (node (lf 172627486720026) (lf 828755800930730020) (lf 172627486720026) (lf 172627486720026)) (lf 1648378493358686254) (lf 94566053412875)) (node (node (lf 84022336846697872777953286) (lf 6124994649384040972300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56629748359235) (lf 891820490707484740) (lf 56629748359235) (lf 56629748359235)) (lf 2105537) (lf 1008922871206674472)) (node (node (lf 2885984291) (lf 828755799856988180) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 3309867) (lf 7822284278442500816950))) (node (node (node (lf 13221568645) (lf 8190984947447971807240) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 891797393312579610) (lf 1450033) (lf 1450033)) (lf 1810645) (lf 3187075)) (node (node (lf 1695919) (lf 8781397851398063046664) (lf 1695919) (lf 1695919)) (node (lf 140200686117039) (lf 8191246171619522560036) (lf 140200686117039) (lf 140200686117039)) (lf 958515) (lf 123154362990688)) (node (node (lf 84122774184073) (lf 936825693675978764) (lf 84122774184073) (lf 84122774184073)) (node (lf 12175256455500754599946) (lf 8781541999571487998020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3211529) (lf 819749698234925100)) (node (node (lf 30239724216359) (lf 7453367392674450538516) (lf 30239724216359) (lf 30239724216359)) (lf 6107603027) (lf 3350935) (lf 1144019866924679232))) (node (node (node (lf 1122313) (lf 5682272789415183171592) (lf 1122313) (lf 1122313)) (node (lf 3557187619) (lf 792724797103849504) (lf 3557187619) (lf 3557187619)) (lf 1843297) (lf 100064618266635)) (node (node (lf 11879456905) (lf 936849886690279432) (lf 11879456905) (lf 11879456905)) (node (lf 106115691421873) (lf 7305766428382346068006) (lf 106115691421873) (lf 106115691421873)) (lf 8121147447) (lf 864785690750451752)) (node (node (lf 12684845197) (lf 936849886958714892) (lf 12684845197) (lf 12684845197)) (lf 59928551661581) (lf 3326223) (lf 981879284820557868)) (node (node (lf 26940786647049) (lf 7674539171474529533974) (lf 26940786647049) (lf 26940786647049)) (lf 14295916741) (lf 3162443) (lf 1144019866925072448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041350228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 7231871356900223533078) (lf 103915460059301) (lf 103915460059301)) (lf 15034122392) (lf 3440987)) (node (node (lf 9887797105876965343236) (lf 8191047997842755108872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 936856480001851424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61029808136231) (lf 9060286504)) (node (node (lf 46732801155093) (lf 8781650052977196253192) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734143692867) (lf 7305793455477668479024) (lf 46734143692867) (lf 46734143692867)) (lf 1720444884563509310) (lf 105557948629032)) (node (node (lf 12819095707) (lf 936830091722489876) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 3277089) (lf 112158239719476))) (node (node (node (lf 1409359877) (lf 5534653800828964536328) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 7305766419586253045782) (lf 4228243499) (lf 4228243499)) (lf 6241869901) (lf 3482023)) (node (node (lf 81605370723245044590002182) (lf 828752500516749320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581245) (lf 7231916400593078714404) (lf 1581245) (lf 1581245)) (lf 1958063) (lf 100064618659894)) (node (node (lf 10268893331) (lf 7305586270103599759372) (lf 10268893331) (lf 10268893331)) (node (lf 12027736546106405347334) (lf 1071964475802632260) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3195139) (lf 1144034160575987752)) (node (node (lf 11476983971) (lf 7231916391796985692180) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 3375413) (lf 1144014369366540342))) (node (node (node (lf 11074183301) (lf 666607513789169672) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 828759098794573850) (lf 35737416605713) (lf 35737416605713)) (lf 12913153249393756454942) (lf 3416479)) (node (node (lf 2214731789) (lf 7674611221371986198536) (lf 2214731789) (lf 2214731789)) (node (lf 864796144030826654) (lf 828759099599880230) (lf 864796144030826654) (lf 864796144030826654)) (lf 679987) (lf 774702702281457688)) (node (node (lf 10268876937) (lf 7674584201973245181964) (lf 10268876937) (lf 10268876937)) (lf 120410416439491) (lf 3326217) (lf 7822284272944942678060)) (node (node (lf 56628003266595) (lf 7453376399873705295892) (lf 56628003266595) (lf 56628003266595)) (lf 1745107) (lf 3522881) (lf 918839885153534016))) (node (node (node (lf 79791760533807327459983364) (lf 6272568599774962565128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100067571941522) (lf 936839987327189024) (lf 100067571941522) (lf 100067571941522)) (lf 1585320401457348640) (lf 119855827861515)) (node (node (lf 1204243) (lf 7305766411889671651336) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151792) (lf 8191237165519779430438) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2089207) (lf 94566053412904)) (node (node (lf 103364428988556) (lf 7674728317161321299980) (lf 103364428988556) (lf 103364428988556)) (lf 114912724082885) (lf 3277077) (lf 94566053888044)) (node (node (lf 10994466657705893576714) (lf 792716001010778134) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295802005) (lf 3342667) (lf 123153356161096))))) (node (node (node (node (node (lf 90117) (lf 8265123241897275113548) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 936831191234117654) (lf 26941055131685) (lf 26941055131685)) (lf 1827015) (lf 3211601)) (node (node (lf 83572548509830) (lf 7453160220494521352200) (lf 83572548509830) (lf 83572548509830)) (node (lf 30239992635415) (lf 891809487940616224) (lf 30239992635415) (lf 30239992635415)) (lf 15101321425) (lf 83571943997464)) (node (node (lf 3422740499) (lf 7453367386077380771848) (lf 3422740499) (lf 3422740499)) (node (lf 5033746499) (lf 828759099868315690) (lf 5033746499) (lf 5033746499)) (lf 206716307161204) (lf 112155286732840)) (node (node (lf 2214846491) (lf 6493929535256949604372) (lf 2214846491) (lf 2214846491)) (lf 121510062301381) (lf 3277079) (lf 918834384642424884))) (node (node (node (lf 1204359) (lf 123153356210272) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 7305676347593705472022) (lf 103915728511117) (lf 103915728511117)) (lf 121510733373595) (lf 3342687)) (node (node (lf 11610988677) (lf 792708304429383688) (lf 11610988677) (lf 11610988677)) (node (lf 12886417590) (lf 999907975236206624) (lf 12886417590) (lf 12886417590)) (lf 1949866) (lf 9060532264)) (node (node (lf 14295408787) (lf 828743704692031500) (lf 14295408787) (lf 14295408787)) (node (lf 13758931139) (lf 7453376415266868084784) (lf 13758931139) (lf 13758931139)) (lf 1153061708850118878) (lf 105561169854504)) (node (node (lf 999903581552459926) (lf 8191093040436098662420) (lf 999903581552459926) (lf 999903581552459926)) (lf 7449731143) (lf 3309861) (lf 119854821228596))) (node (node (node (lf 4630618117) (lf 6272523563778688778248) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 8191237156723686408214) (lf 12819243183) (lf 12819243183)) (lf 14832853205) (lf 3375481)) (node (node (lf 1695889) (lf 828753600028393480) (lf 1695889) (lf 1695889)) (node (lf 8523358271) (lf 936849888569327652) (lf 8523358271) (lf 8523358271)) (lf 1958097) (lf 123154362794056)) (node (node (lf 6715326495144419672198) (lf 738667307118886924) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535120453641) (lf 999910180299456586) (lf 44535120453641) (lf 44535120453641)) (lf 3285391) (lf 864785690750517292)) (node (node (lf 29140078370853) (lf 891813891221798932) (lf 29140078370853) (lf 29140078370853)) (lf 12396576851988690042896) (lf 3359031) (lf 9371927874227233570870))) (node (node (node (lf 188423) (lf 7010429355525432049672) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 7674737332057157451802) (lf 12953460909) (lf 12953460909)) (lf 15101321375) (lf 3359103)) (node (node (lf 5435957257) (lf 7674638242969750470664) (lf 5435957257) (lf 5435957257)) (node (lf 1144019320927797406) (lf 882806693175001126) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16510501042) (lf 981868287690866712)) (node (node (lf 6107127827) (lf 7010555458514021908492) (lf 6107127827) (lf 6107127827)) (lf 1679437) (lf 3293453) (lf 94566053642284)) (node (node (lf 88859811120685952419553286) (lf 8191264177221939052564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1728707) (lf 3227975) (lf 8265123235300205346880)))) (node (node (node (node (lf 548871) (lf 9371954907919625748556) (lf 548871) (lf 548871)) (node (lf 59926403964965) (lf 828752501456273430) (lf 59926403964965) (lf 59926403964965)) (lf 1630359) (lf 3375445)) (node (node (lf 614411) (lf 693629111553441800) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 108863999754272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 17248821457) (lf 1008889888475185176)) (node (node (lf 12013707411) (lf 7453376393276635529224) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 7674737340853250474026) (lf 13624713411) (lf 13624713411)) (lf 2105533) (lf 139646432870440)) (node (node (lf 2080595991) (lf 7674521155976508391444) (lf 2080595991) (lf 2080595991)) (lf 990906280989769868) (lf 3162395) (lf 954868679756480564))) (node (node (node (lf 1335435) (lf 101164197519368) (lf 1335435) (lf 1335435)) (node (lf 846773498580074636) (lf 7674638250666331865110) (lf 846773498580074636) (lf 846773498580074636)) (lf 999920078253867210) (lf 3514795)) (node (node (lf 253969) (lf 891787497707929608) (lf 253969) (lf 253969)) (node (lf 4228210715) (lf 7231871364596804927524) (lf 4228210715) (lf 4228210715)) (lf 200118431744044) (lf 1008900883591462956)) (node (node (lf 954846693886673028) (lf 7674512144379207122956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13758931077) (lf 936853188446388286) (lf 13758931077) (lf 13758931077)) (lf 17249067233) (lf 139646433034280)) (node (node (lf 10625756967207516225552) (lf 7674593213570546450452) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14966989007) (lf 3309863) (lf 8053899316))) (node (node (node (lf 9463472261) (lf 7305541231908302716936) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 7674755344256643710998) (lf 16040452267) (lf 16040452267)) (lf 15101305037) (lf 3473785)) (node (node (lf 1695879) (lf 7453232278088559411208) (lf 1695879) (lf 1695879)) (node (lf 69823216672799) (lf 7674728330355460833316) (lf 69823216672799) (lf 69823216672799)) (lf 2105521) (lf 116557293076564)) (node (node (lf 18143619768329) (lf 882782497342226444) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663051) (lf 7674737351848366751806) (lf 1663051) (lf 1663051)) (lf 3547567) (lf 1008900880973856812)) (node (node (lf 11611185285) (lf 1071957876316946452) (lf 11611185285) (lf 11611185285)) (lf 14027432081) (lf 3391803) (lf 1144014369366786102))) (node (node (node (lf 1237127) (lf 7674512142180183867400) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 882795691481792544) (lf 1466419) (lf 1466419)) (lf 17114587343) (lf 3539327)) (node (node (lf 9731940489) (lf 882806691161735176) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028256) (lf 999900283486847014) (lf 175926223028256) (lf 175926223028256)) (lf 2023543) (lf 1143997876692516888)) (node (node (lf 981871590588432522) (lf 882806691430170636) (lf 981871590588432522) (lf 981871590588432522)) (lf 51132727140421) (lf 3244303) (lf 8265096202707324796972)) (node (node (lf 26940786663461) (lf 7010456384819777716246) (lf 26940786663461) (lf 26940786663461)) (lf 12544308438262509879316) (lf 3424585) (lf 9371954901322555981888)))) (node (node (node (node (lf 286739) (lf 9371927890719907987540) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 8191093041535610290198) (lf 97318390292645) (lf 97318390292645)) (lf 1745049) (lf 3539285)) (node (node (lf 1663115) (lf 7305604282303086018568) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 882809985133166624) (lf 135802505322647) (lf 135802505322647)) (lf 1613989) (lf 94567060045864)) (node (node (lf 12013756563) (lf 7674755336560062316552) (lf 12013756563) (lf 12013756563)) (node (lf 945866985711370435) (lf 936849889374634032) (lf 945866985711370435) (lf 945866985711370435)) (lf 69826438225983) (lf 1008906378532012072)) (node (node (lf 6375596055) (lf 101165002129428) (lf 6375596055) (lf 6375596055)) (lf 5436465227) (lf 3178785) (lf 1144019866924613684))) (node (node (node (lf 1597603) (lf 792723702222815268) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 891813891356016662) (lf 4228259887) (lf 4228259887)) (lf 1810525) (lf 3244399)) (node (node (lf 647179) (lf 1071931485487104008) (lf 647179) (lf 647179)) (node (lf 172627486654490) (lf 7305676355290286866468) (lf 172627486654490) (lf 172627486654490)) (lf 13503584176538181550126) (lf 9060286516)) (node (node (lf 10256524826167014998022) (lf 6493929530858903093260) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 56630151028807) (lf 909834889216999492) (lf 56630151028807) (lf 56630151028807)) (lf 17248821441) (lf 116556286296104)) (node (node (lf 2886000675) (lf 7231889370199221420052) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 3211569) (lf 8043645207327418089526))) (node (node (node (lf 10000375941) (lf 8781280757807751200776) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 828752501724708890) (lf 35737416622125) (lf 35737416622125)) (lf 1810637) (lf 3219847)) (node (node (lf 7600842271574581133446) (lf 6494019600652427411464) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 140200686117023) (lf 8191291207615796346916) (lf 140200686117023) (lf 140200686117023)) (lf 974931) (lf 1144037459715145824)) (node (node (lf 10268893333) (lf 6493992581253686394892) (lf 10268893333) (lf 10268893333)) (node (lf 13893214411) (lf 7674755369545411149892) (lf 13893214411) (lf 13893214411)) (lf 3227913) (lf 9371765739143089799212)) (node (node (lf 56628003282983) (lf 7674728321559367811092) (lf 56628003282983) (lf 56628003282983)) (lf 5704933443) (lf 3375425) (lf 7822338327135587500096))) (node (node (node (lf 40133852209157) (lf 675614713043927048) (lf 40133852209157) (lf 40133852209157)) (node (lf 450611) (lf 101166210138144) (lf 450611) (lf 450611)) (lf 53332689952801) (lf 9060286475)) (node (node (lf 14026940553) (lf 999900281473581064) (lf 14026940553) (lf 14026940553)) (node (lf 106115691389105) (lf 7305793449980110340134) (lf 106115691389105) (lf 106115691389105)) (lf 8523800679) (lf 94562832187432)) (node (node (lf 14832328845) (lf 999900281742016524) (lf 14832328845) (lf 14832328845)) (lf 100344827939109294114947140) (lf 3178773) (lf 9371927868729675431980)) (node (node (lf 1333091880732491784) (lf 8191048005539336503318) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14295916693) (lf 3195211) (lf 1144030862041055304)))) (node (node (node (node (lf 1106053) (lf 1008926171352268890) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7305658333195195957270) (lf 95119232770189) (lf 95119232770189)) (lf 1794139) (lf 3162463)) (node (node (lf 81000834017446539126980612) (lf 8781343808202534502408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 999906875724562464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65427854647335) (lf 112159246352424)) (node (node (lf 10182836929063844724740) (lf 5534689831825006821388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 46734412161093) (lf 7453367408067613327408) (lf 46734412161093) (lf 46734412161093)) (lf 1720444884026638398) (lf 918839882200645672)) (node (node (lf 14966579355) (lf 999880487445200916) (lf 14966579355) (lf 14966579355)) (lf 5302214727) (lf 3326241) (lf 1144026463994478644))) (node (node (node (lf 2483101701) (lf 5682227753418909384712) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 7674701301061115166742) (lf 4228243495) (lf 4228243495)) (lf 6510321749) (lf 3359091)) (node (node (lf 1187979) (lf 7010501413119470108680) (lf 1187979) (lf 1187979)) (node (lf 1548461) (lf 7305703376888051138596) (lf 1548461) (lf 1548461)) (lf 17114718415) (lf 105562176553024)) (node (node (lf 10671562903) (lf 7453160222693544607756) (lf 10671562903) (lf 10671562903)) (node (lf 12027736546106338197510) (lf 909835988728627270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3219847) (lf 123153356161064)) (node (node (lf 12013854883) (lf 7305703368091958116372) (lf 12013854883) (lf 12013854883)) (lf 53331750412361) (lf 3391797) (lf 918834387595395126))) (node (node (node (lf 13221666949) (lf 6051198663690790535176) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 891813891624452122) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12913288357932668928030) (lf 3441021)) (node (node (lf 3288473613) (lf 828759097586614280) (lf 3288473613) (lf 3288473613)) (node (lf 1144019871287656622) (lf 7231916401692590342182) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 13651122103079349665842) (lf 7084324427007554584600)) (node (node (lf 12416393365) (lf 828753600296828940) (lf 12416393365) (lf 12416393365)) (lf 13893198019) (lf 3178765) (lf 8043645201829859950636)) (node (node (lf 56628540137507) (lf 7674737328758622568468) (lf 56628540137507) (lf 56628540137507)) (lf 14698586323) (lf 3547567) (lf 9371864829330008408128))) (node (node (node (lf 79791760605864921497911300) (lf 6493929528659879837704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460461703204) (lf 101166478606368) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1585320401457250336) (lf 123154362793995)) (node (node (lf 1543675923) (lf 7674701293364533772296) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620096901296) (lf 8781532975879558823974) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17114783927) (lf 1144008871808172072)) (node (node (lf 120956615032972) (lf 7674737324360576057356) (lf 120956615032972) (lf 120956615032972)) (lf 121510062301387) (lf 3293461) (lf 1144008871808647212)) (node (node (lf 11745468587) (lf 101165136347158) (lf 11745468587) (lf 11745468587)) (lf 990909030104334484) (lf 3391821) (lf 139646433427528))))) (node (node (node (node (node (lf 155653) (lf 981896877006602316) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 999881586956828694) (lf 26941055131661) (lf 26941055131661)) (lf 2023647) (lf 3244369)) (node (node (lf 106507) (lf 7674521149379438624776) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 936845484885409824) (lf 34638307581975) (lf 34638307581975)) (lf 17248821471) (lf 918817895927611416)) (node (node (lf 5570224147) (lf 7674728314962298044424) (lf 5570224147) (lf 5570224147)) (node (lf 5570617411) (lf 7010555475006696325162) (lf 5570617411) (lf 5570617411)) (lf 25233924212) (lf 116553870114856)) (node (node (lf 2214846487) (lf 828744804740546580) (lf 2214846487) (lf 2214846487)) (lf 114912724033677) (lf 3293463) (lf 1144014369366392884))) (node (node (node (lf 1335431) (lf 1144037459111116896) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 828759098526138390) (lf 103915460010125) (lf 103915460010125)) (lf 122610245066955) (lf 3408225)) (node (node (lf 13758472325) (lf 101164196823048) (lf 13758472325) (lf 13758472325)) (node (lf 105565532897432) (lf 1071965570347876384) (lf 105565532897432) (lf 105565532897432)) (lf 15973564586) (lf 9060679720)) (node (node (lf 10268876933) (lf 7231790286609372577804) (lf 10268876933) (lf 10268876933)) (node (lf 14295802051) (lf 7674737344151785357360) (lf 14295802051) (lf 14295802051)) (lf 1153061708850118846) (lf 1144019866924613672)) (node (node (lf 53330676293657) (lf 828753600833699860) (lf 53330676293657) (lf 53330676293657)) (lf 7449862223) (lf 3162407) (lf 1144034160575987764))) (node (node (node (lf 2483200005) (lf 6493884492663606050824) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 8781532967083465801750) (lf 16040468655) (lf 16040468655)) (lf 14832853197) (lf 3408249)) (node (node (lf 1695883) (lf 7010510420318724866056) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 999900283352629284) (lf 69823350956087) (lf 69823350956087)) (lf 1958065) (lf 9060532296)) (node (node (lf 1253401) (lf 747674506507845644) (lf 1253401) (lf 1253401)) (node (lf 44535120437257) (lf 999913478834339920) (lf 44535120437257) (lf 44535120437257)) (lf 3318163) (lf 94562832252972)) (node (node (lf 29139809902597) (lf 909828289731313684) (lf 29139809902597) (lf 29139809902597)) (lf 12396644407632502292496) (lf 3408183) (lf 1008906380142968886))) (node (node (node (lf 319495) (lf 7231790284410349322248) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 747687700647411744) (lf 11879686289) (lf 11879686289)) (lf 14967070927) (lf 3383707)) (node (node (lf 3288604689) (lf 8191147077034557440008) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 891813892429758502) (lf 1581121) (lf 1581121)) (lf 991349) (lf 1008889885857742872)) (node (node (lf 10404368998033136959498) (lf 7231916387398939181068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 44535388921925) (lf 3326221) (lf 1144008871808401452)) (node (node (lf 95668720124038) (lf 8191291198819703324692) (lf 95668720124038) (lf 95668720124038)) (lf 1728659) (lf 3260743) (lf 981890279936835648)))) (node (node (node (node (lf 155659) (lf 1144026463994839116) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 7231862349700968775702) (lf 59926403964941) (lf 59926403964941)) (lf 2023575) (lf 3391829)) (node (node (lf 1155211) (lf 6125012661583527231496) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 114361557975072) (lf 105015777091763) (lf 105015777091763)) (lf 1153045214564942032) (lf 83571944243224)) (node (node (lf 14161191059) (lf 7674737322161552801800) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 855785096081817648) (lf 14161584323) (lf 14161584323)) (lf 1810621) (lf 864791188308672552)) (node (node (lf 4228112411) (lf 8191029990041315360788) (lf 4228112411) (lf 4228112411)) (lf 990904631520952460) (lf 3195163) (lf 981890277923356724))) (node (node (node (lf 1597579) (lf 936823497136144392) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 8191147084731138834454) (lf 1433647) (lf 1433647)) (lf 999920078253867162) (lf 3457383)) (node (node (lf 385041) (lf 909801896485847048) (lf 385041) (lf 385041)) (node (lf 3422904347) (lf 7305658340891777351716) (lf 3422904347) (lf 3422904347)) (lf 1957999) (lf 94566053412871)) (node (node (lf 30238247673875) (lf 675616912067182604) (lf 30238247673875) (lf 30238247673875)) (node (lf 14295801989) (lf 999903583229689918) (lf 14295801989) (lf 14295801989)) (lf 17249067201) (lf 112158239719464)) (node (node (lf 87046201075363972919787536) (lf 8191102047635353419796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 16040730831) (lf 3457321) (lf 139646433280052))) (node (node (node (lf 10000343173) (lf 7453115184498247565320) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 8191291199919214952470) (lf 12819226791) (lf 12819226791)) (lf 1843421) (lf 3506553)) (node (node (lf 1433759) (lf 7674593206973476683784) (lf 1433759) (lf 1433759)) (node (lf 106115691372703) (lf 7453376408669798318116) (lf 106115691372703) (lf 106115691372703)) (lf 1712305) (lf 119855827959898)) (node (node (lf 18143619751945) (lf 891789696731185164) (lf 18143619751945) (lf 18143619751945)) (node (lf 99739700883462732043010058) (lf 7674737355146901635140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3383707) (lf 94566053478444)) (node (node (lf 94569074278532) (lf 7305766418486741418004) (lf 94569074278532) (lf 94569074278532)) (lf 1008921229322190992) (lf 3440955) (lf 1144014369366933558))) (node (node (node (lf 1368199) (lf 8191020976244990836744) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 891802890870751264) (lf 3691421747) (lf 3691421747)) (lf 17114587295) (lf 83571943604235)) (node (node (lf 11879456909) (lf 891813890416492552) (lf 11879456909) (lf 11879456909)) (node (lf 175926222913568) (lf 1071957877524906022) (lf 175926222913568) (lf 175926222913568)) (lf 8523817079) (lf 94561490010152)) (node (node (lf 10403094669) (lf 891813890684928012) (lf 10403094669) (lf 10403094669)) (lf 59928820162629) (lf 3260687) (lf 954857687056285740)) (node (node (lf 22542605918217) (lf 7231817313704694988822) (lf 22542605918217) (lf 22542605918217)) (lf 12544308434414017740820) (lf 3457353) (lf 105561170165824)))) (node (node (node (node (lf 548883) (lf 1008922872817385556) (lf 548883) (lf 548883)) (node (lf 103915728511147) (lf 6494001593950499291158) (lf 103915728511147) (lf 103915728511147)) (lf 1843353) (lf 3359067)) (node (node (lf 1155085) (lf 7453178234893030866952) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 891820483057057824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1605796) (lf 9060122664)) (node (node (lf 7748434236364146507923) (lf 8191291192222633558024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 999900284157935664) (lf 1613893) (lf 1613893)) (lf 1720444884563640414) (lf 100063611633704)) (node (node (lf 6375858207) (lf 882786895388737556) (lf 6375858207) (lf 6375858207)) (lf 5436465223) (lf 3211553) (lf 8053653556))) (node (node (node (lf 7158066364012550996100) (lf 936856482484977732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 936849887629803542) (lf 7449485359) (lf 7449485359)) (lf 6510321755) (lf 3285391)) (node (node (lf 385055) (lf 6125057697579801018376) (lf 385055) (lf 385055)) (node (lf 172626681348122) (lf 828759099465662500) (lf 172626681348122) (lf 172626681348122)) (lf 2089199) (lf 123154362794036)) (node (node (lf 10256632915856673923078) (lf 828744804203675660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12027628456416746422278) (lf 936856486981271620) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3162371) (lf 1144030862041055272)) (node (node (lf 11476967587) (lf 7305676346494193844244) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 3244337) (lf 864791192066850870))) (node (node (node (lf 11074117765) (lf 5534689829625983565832) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 7305649328194964455450) (lf 35737416622121) (lf 35737416622121)) (lf 1826911) (lf 3375485)) (node (node (lf 1187857) (lf 828755799051681800) (lf 1187857) (lf 1187857)) (node (lf 140200551833775) (lf 828755801064947750) (lf 140200551833775) (lf 140200551833775)) (lf 974899) (lf 9060679782)) (node (node (lf 10268893321) (lf 7010501415318493364236) (lf 10268893321) (lf 10268893321)) (node (lf 13758980291) (lf 8191291225207982391364) (lf 13758980291) (lf 13758980291)) (lf 3260681) (lf 864785691287486508)) (node (node (lf 56628540153895) (lf 8191237155624174780436) (lf 56628540153895) (lf 56628540153895)) (lf 5704933395) (lf 3408193) (lf 8043699256020504772672))) (node (node (node (lf 40134926082057) (lf 6051207670890045292552) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388643) (lf 882796790993436704) (lf 12282388643) (lf 12282388643)) (lf 53332555735073) (lf 112159246352395)) (node (node (lf 14027202705) (lf 1071957875511640072) (lf 14027202705) (lf 14027202705)) (node (lf 106115557171377) (lf 7453367402570055188518) (lf 106115557171377) (lf 106115557171377)) (lf 8523800631) (lf 981879282806915112)) (node (node (lf 12684796045) (lf 7305766414088694906892) (lf 12684796045) (lf 12684796045)) (lf 100344827939107644646129676) (lf 3195157) (lf 1008900882584829996)) (node (node (lf 1400875) (lf 738672804677025814) (lf 1400875) (lf 1400875)) (lf 14832804037) (lf 3260747) (lf 119854821228616)))) (node (node (node (node (lf 1204357) (lf 9371954915616207143002) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 7674593214670058078230) (lf 103915460059277) (lf 103915460059277)) (lf 52232909840411) (lf 3244383)) (node (node (lf 9887797121270329483274) (lf 738665108095631368) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653869361651826838) (lf 1071964470836232224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13208400242012121219110) (lf 116557292929064)) (node (node (lf 10182981044251920580612) (lf 666609712812425228) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 7674728336952530599984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 141304358887615) (lf 954868679756480552)) (node (node (lf 12819095703) (lf 828752501322055700) (lf 12819095703) (lf 12819095703)) (lf 6375989323) (lf 3178789) (lf 1008922871206674484))) (node (node (node (lf 4630585349) (lf 630578716770140168) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8191210135125922136086) (lf 7449468967) (lf 7449468967)) (lf 6510321741) (lf 3424627)) (node (node (lf 1187975) (lf 7674584199774221926408) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 7674638258362913259556) (lf 1564735) (lf 1564735)) (lf 17114718383) (lf 918839886160166976)) (node (node (lf 12282175639) (lf 7674521151578461880332) (lf 12282175639) (lf 12282175639)) (node (lf 113263053914246) (lf 936857586492899398) (lf 113263053914246) (lf 113263053914246)) (lf 3227907) (lf 1144037459110920232)) (node (node (lf 12013887651) (lf 7674638249566820237332) (lf 12013887651) (lf 12013887651)) (lf 53331750395977) (lf 3424565) (lf 954863184614424630))) (node (node (node (lf 13221798021) (lf 6124985639985762959368) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 936849887898239002) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101321435) (lf 3473789)) (node (node (lf 5435957261) (lf 7010555456314998652936) (lf 5435957261) (lf 5435957261)) (node (lf 1144019871287656606) (lf 7305703377987562766374) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2023635) (lf 774702706844860440)) (node (node (lf 12416393353) (lf 7231871351402665394188) (lf 12416393353) (lf 12416393353)) (lf 14698537163) (lf 3195149) (lf 8265006130714777223212)) (node (node (lf 56628540203047) (lf 8191246162823429537812) (lf 56628540203047) (lf 56628540203047)) (lf 14295916739) (lf 3195205) (lf 8043735284817523802176))) (node (node (node (lf 684626317392527492) (lf 828744803935240200) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1387172460461703188) (lf 891806189405683744) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1585320401323032608) (lf 9060532235)) (node (node (lf 1812111379) (lf 8191210127429340741640) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 7674737338654227218470) (lf 1597507) (lf 1597507)) (lf 2023607) (lf 100059182432296)) (node (node (lf 120958896783508) (lf 675621310113693716) (lf 120958896783508) (lf 120958896783508)) (lf 114912724082829) (lf 3162391) (lf 1144008871808794668)) (node (node (lf 11611234467) (lf 855766396733489174) (lf 11611234467) (lf 11611234467)) (lf 1827027) (lf 3457357) (lf 8043735291414593568844))))) (node (node (node (node (node (lf 286725) (lf 9371927886321861476428) (lf 286725) (lf 286725)) (node (lf 59926672416811) (lf 6125057705276382412822) (lf 59926672416811) (lf 59926672416811)) (lf 1826967) (lf 3260753)) (node (node (lf 221195) (lf 8191029983444245594120) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 104465953177632) (lf 65424633159703) (lf 65424633159703)) (lf 141302345490641) (lf 954846692946640920)) (node (node (lf 10134659219) (lf 8191237149027105013768) (lf 10134659219) (lf 10134659219)) (node (lf 6644359235) (lf 855785095679164458) (lf 6644359235) (lf 6644359235)) (lf 208914994790492) (lf 123151745187880)) (node (node (lf 4228128799) (lf 7231799298206673846292) (lf 4228128799) (lf 4228128799)) (lf 121510062301325) (lf 3326231) (lf 105557948629044))) (node (node (node (lf 1597575) (lf 139646433427558) (lf 1597575) (lf 1597575)) (node (lf 846773498580123812) (lf 7231916392896497319958) (lf 846773498580123812) (lf 846773498580123812)) (lf 122610245001371) (lf 3440993)) (node (node (lf 13758734477) (lf 855758700152094728) (lf 13758734477) (lf 13758734477)) (node (lf 12416630936) (lf 936859778536783904) (lf 12416630936) (lf 12416630936)) (lf 1654954) (lf 139647037456424)) (node (node (lf 14295441557) (lf 7305577262904345001996) (lf 14295441557) (lf 14295441557)) (node (lf 14295867589) (lf 882809992917844030) (lf 14295867589) (lf 14295867589)) (lf 1153061708849987774) (lf 6845693992)) (node (node (lf 10625612834976808763408) (lf 7231871355800711905300) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14027448523) (lf 3211559) (lf 123153356161076))) (node (node (node (lf 4630683653) (lf 828739306377019400) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 7674737329858134196246) (lf 11745452199) (lf 11745452199)) (lf 1810651) (lf 3424633)) (node (node (lf 1302663) (lf 7231871349203642138632) (lf 1302663) (lf 1302663)) (node (lf 8523341879) (lf 7305766427282834440228) (lf 8523341879) (lf 8523341879)) (lf 17248936113) (lf 9060679752)) (node (node (lf 18143619768341) (lf 792710503452639244) (lf 18143619768341) (lf 18143619768341)) (node (lf 1477224663142154308) (lf 1071971072872398928) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3326211) (lf 918828887084269612)) (node (node (lf 10773096719422698307588) (lf 936849887495585812) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12396644407632502259728) (lf 3522871) (lf 9371954895824997842998))) (node (node (node (lf 581639) (lf 7305577260705321746440) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 792723697592205344) (lf 12953460881) (lf 12953460881)) (lf 17114587355) (lf 3408255)) (node (node (lf 5436088337) (lf 8781442887394336833544) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 909828290939273254) (lf 35738356162593) (lf 35738356162593)) (lf 958549) (lf 83570937364504)) (node (node (lf 14698143899) (lf 7305703363693911605260) (lf 14698143899) (lf 14698143899)) (lf 44535388921869) (lf 3162383) (lf 918828890037256236)) (node (node (lf 100066766635142) (lf 8781587009179482718228) (lf 100066766635142) (lf 100066766635142)) (lf 1744981) (lf 3293511) (lf 9371927879724791709760)))) (node (node (node (node (lf 286731) (lf 8265123246295321624660) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 7305649325995941199894) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568218308758) (lf 3424597)) (node (node (lf 1269899) (lf 828747002958528520) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 122058139484192) (lf 135802505339063) (lf 135802505339063)) (lf 6913024067) (lf 83571944390680)) (node (node (lf 10403111059) (lf 8191246156226359771144) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 882806693846089776) (lf 13624729795) (lf 13624729795)) (lf 17181671612) (lf 100060390408232)) (node (node (lf 6375596059) (lf 7674539170375017906196) (lf 6375596059) (lf 6375596059)) (lf 990906280989720716) (lf 3244315) (lf 1008911876090232884))) (node (node (node (lf 1335443) (lf 792710508083281932) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 855785094336987158) (lf 3288719403) (lf 3288719403)) (lf 999920078253801626) (lf 3342701)) (node (node (lf 647185) (lf 936823494652723208) (lf 647185) (lf 647185)) (node (lf 172627486720042) (lf 7674593222366639472676) (lf 172627486720042) (lf 172627486720042)) (lf 69826438291503) (lf 94567060668460)) (node (node (lf 30238650343447) (lf 6051207673089068548108) (lf 30238650343447) (lf 30238650343447)) (node (lf 954875284410613892) (lf 1071961177267748926) (lf 954875284410613892) (lf 954875284410613892)) (lf 2105569) (lf 1144026463994478632)) (node (node (lf 2617548835) (lf 8781397857995132813332) (lf 2617548835) (lf 2617548835)) (lf 13893198023) (lf 3162411) (lf 139646433427508))) (node (node (node (lf 11074084997) (lf 7674476113383164837896) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 882790193923620890) (lf 16040583343) (lf 16040583343)) (lf 14832804045) (lf 3539321)) (node (node (lf 1695903) (lf 8191102041038283653128) (lf 1695903) (lf 1695903)) (node (lf 140200686117047) (lf 7674737337554715590692) (lf 140200686117047) (lf 140200686117047)) (lf 140753461969072) (lf 123154362843232)) (node (node (lf 1261025489527668744) (lf 909804095509102604) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12175202411205714526218) (lf 8191246189211708604484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3178761) (lf 1144008871808237612)) (node (node (lf 30239321546787) (lf 7305793440084505690132) (lf 30239321546787) (lf 30239321546787)) (lf 1728595) (lf 3522875) (lf 105561169920064))) (node (node (node (lf 1630343) (lf 8781316786604770230280) (lf 1630343) (lf 1630343)) (node (lf 434227) (lf 936838887815544864) (lf 434227) (lf 434227)) (lf 9371954918371161129118) (lf 9060024331)) (node (node (lf 14026940557) (lf 909828288926007304) (lf 14026940557) (lf 14026940557)) (node (lf 106115691421881) (lf 7231979452087373643814) (lf 106115691421881) (lf 106115691421881)) (lf 8121147495) (lf 819749693805658152)) (node (node (lf 12684845205) (lf 909828289194442764) (lf 12684845205) (lf 12684845205)) (lf 44535388872717) (lf 3293455) (lf 9371900847131911159852)) (node (node (lf 26940786663433) (lf 7305604289999667413014) (lf 26940786663433) (lf 26940786663433)) (lf 12544308438262509764628) (lf 3490121) (lf 1144019866924924992)))) (node (node (node (node (lf 548899) (lf 9371954912317672259668) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 828753600967917590) (lf 97318390292621) (lf 97318390292621)) (lf 15101239449) (lf 3391835)) (node (node (lf 9887652990688889487364) (lf 7674539163777948139528) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 909834881834975264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 56631493189671) (lf 100064618266664)) (node (node (lf 1220629) (lf 8781587002582412951560) (lf 1220629) (lf 1220629)) (node (lf 42336097181763) (lf 1071957878195994672) (lf 42336097181763) (lf 42336097181763)) (lf 1720444884563640382) (lf 1144014369366392872)) (node (node (lf 10671579287) (lf 891794094777696276) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 3244321) (lf 139646433034292))) (node (node (node (lf 872488965) (lf 5460866824533992112136) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 999900282413105174) (lf 3154468903) (lf 3154468903)) (lf 6241869909) (lf 3309935)) (node (node (lf 647199) (lf 6493992579054663139336) (lf 647199) (lf 647199)) (node (lf 12953559213) (lf 7010555471708161441828) (lf 12953559213) (lf 12953559213)) (lf 1958095) (lf 100064618414134)) (node (node (lf 10256632915856606773254) (lf 7231799293808627335180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 98531217785703672605851654) (lf 999906881764573252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3187075) (lf 119854821228584)) (node (node (lf 12013838499) (lf 828759098391920660) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 3309873) (lf 100063611781174))) (node (node (node (lf 13221601413) (lf 5682263782215928414216) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 828753601236353050) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701915) (lf 3391869)) (node (node (lf 1140957193) (lf 7305676339897124077576) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833759) (lf 7305676356389798494246) (lf 140200551833759) (lf 140200551833759)) (lf 811091) (lf 83570937102360)) (node (node (lf 12416393367) (lf 7305649320498383061004) (lf 12416393367) (lf 12416393367)) (node (lf 14698520779) (lf 8191291228506517274698) (lf 14698520779) (lf 14698520779)) (lf 3293449) (lf 7527136367765052981292)) (node (node (lf 30239724199971) (lf 8781532965983954173972) (lf 30239724199971) (lf 30239724199971)) (lf 6107586627) (lf 3440961) (lf 8265060184905422045248))) (node (node (node (lf 79790579942186610048679940) (lf 6124994647185017716744) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 891803990382395424) (lf 12282388627) (lf 12282388627)) (lf 1585320401457348688) (lf 116557292929035)) (node (node (lf 936845489248239752) (lf 7231979435594699227144) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 141300197695665) (lf 7674728331454972461094) (lf 141300197695665) (lf 141300197695665)) (lf 7986798647) (lf 1008900880973791272)) (node (node (lf 14832279693) (lf 7305793435686459179020) (lf 14832279693) (lf 14832279693)) (lf 100344827939109294114897932) (lf 3227925) (lf 9371954890327439704108)) (node (node (lf 3154485291) (lf 747680004065984534) (lf 3154485291) (lf 3154485291)) (lf 14832803989) (lf 3293515) (lf 1144034160575987784)))) (node (node (node (node (lf 1335429) (lf 119854821326938) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 8191102048734865047574) (lf 103915728511141) (lf 103915728511141)) (lf 12765570287955625001034) (lf 3277151)) (node (node (lf 11611021453) (lf 747672307484590088) (lf 11611021453) (lf 11611021453)) (node (lf 9076653868811560468630) (lf 909835981346619424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040681643) (lf 119855827861544)) (node (node (lf 83418980840614172431630340) (lf 6124985642184786214924) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11953832472922519257092) (lf 8191237171017337569328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 141304358756543) (lf 981890277923356712)) (node (node (lf 14966579351) (lf 7305649324896429572116) (lf 14966579351) (lf 14966579351)) (lf 7449731147) (lf 3195173) (lf 116556286296116))) (node (node (node (lf 1409392645) (lf 6051162634893771505672) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 7305793441184017317910) (lf 7449600047) (lf 7449600047)) (lf 6241820749) (lf 3506547)) (node (node (lf 1302673) (lf 8191093033839028895752) (lf 1302673) (lf 1302673)) (node (lf 4362592311) (lf 855785095276511268) (lf 4362592311) (lf 4362592311)) (lf 17114718415) (lf 116557292929096)) (node (node (lf 12282159251) (lf 8191029985643268849676) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453701) (lf 999907981276201030) (lf 44535120453701) (lf 44535120453701)) (lf 3252619) (lf 8053899304)) (node (node (lf 1351717) (lf 855785094202769428) (lf 1351717) (lf 1351717)) (lf 53331750363153) (lf 3506485) (lf 9371900852629469298742))) (node (node (node (lf 1105927) (lf 6493920521460625080328) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681310224) (lf 999900282681540634) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 140202833862875) (lf 3506557)) (node (node (lf 2214731785) (lf 7231916385199915925512) (lf 2214731785) (lf 2214731785)) (node (lf 1144019871287591070) (lf 7674638259462424887334) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 2023603) (lf 9371720692151699734552)) (node (node (lf 828746454143238280) (lf 7305658327697637818380) (lf 828746454143238280) (lf 828746454143238280)) (lf 14698504387) (lf 3244301) (lf 864785694508711980)) (node (node (lf 88858040197222780681601030) (lf 8781541973183208931348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295916691) (lf 3162439) (lf 954868682172563520))) (node (node (node (lf 79174032212100) (lf 7231799291609604079624) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 101166881308704) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101321437) (lf 83571943735320)) (node (node (lf 3422724115) (lf 8781505937789120135176) (lf 3422724115) (lf 3422724115)) (node (lf 4765294659) (lf 8191246172719034187814) (lf 4765294659) (lf 4765294659)) (lf 206716307161204) (lf 105557411659816)) (node (node (lf 120958896783500) (lf 6051207677487115059220) (lf 120958896783500) (lf 120958896783500)) (lf 121509793849541) (lf 3211543) (lf 864791188308672564)) (node (node (lf 783720904639398026) (lf 882787994900365334) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728711) (lf 3490125) (lf 8265096220299510841420))))))
set_option maxRecDepth 524288 in
private def p21547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176e32885f08bb3176c2ec45cf8bb6173a2e0c5db0b8118a631586288c2318ac30845ff8c5617fa2f7c62b0bdd17f631c862c8bdb18e42fe45d18c7217b22a3c6650a8d12ae2e884aa8c47174431146098ba21822310c6210c6d168e31085a28b3318d42cc45398ca614e22eec6530bb9167e329859e8a0f1984283463b8cbe141a317c6570a0d16be32e85068b4b196c28344db8c7e136a2a3c63b09b512ae31784aa8033151c00c45418a82006229ec53d003114e629c80188a6b14d400c458b81be01845fe45758202018c5e9455389d2301a1ebc091170d0866048821886c3024c1b040a9811a02a20f3c06d03cd079603681e483d301b40f441ff812207fa156c09116c1050e0358142810701a4041420783de03940c181b3010e08c403280fd029a00e45fa854f0aa2154c32886530c8214d42c585a50b5e15d42cb801902ca2fa45d881f9023a06a424783d7055a13dc103843b0ca92ff65fe8076988308040e64c3f81c22fd20bdc4c10a1d05e60bd850d02f130f630083c4987711bc1f084308bf317442fc4b7f809e2dfa03ec04d00f930e6328858a9783021406d820f0082025a30fc063178115b607d8147026102e605c856d0c6a187c22c4c378ada02e20a8c545013501f60a8807c8af318d42bc4c3585ce069a615c5df0a9d159e05c8c2b0acd2f2e080818b0a7d17ce32985f284cb0994069457d979615f2619c411065d2f9e1a283c08bc7063404385e296e711c45b945e382020a1429f456b817215ac32085e317cd30c624c856e985f0d8c1e14c2d806e026a2b7c0b90ade188431b84b29857194430083c28ae315c405c413380c2052c0994b6f88e62dba614cbfb0c092ece2b380b88b572ecc0f045638ac616aa613c06103da00ec03b4bbf8296037c0f78231177d3096173825e97cb11cc1e34bbf80c22f9431085ab03be004c0038bbe97cb01842ab858517c9163e2c0858e8a77006405c853b0a7117a62e885e88a8b151405c4c2380aa086c610c1b5039915a62b480b896df02e41e38b6f0acd2ff65fe81a6983f098c1144c178296305a60ecbfb0abd2e762728b9c98370b0c1744c198cce172e32c85ca982f018406f8185034e04c460ac5810b2d304e30485d10ac916c62d885638c42158a608c0ed044209a2607c6470bad30361618bf68a031404605c5070c8a196432b4bc1834e2f042cb45ad8c7216b2281c4e50a05185e32c86168c8f19243234c098ade02e2281c50307a210dc32283eb0c1b196430645d389d209bc13e45c98ba61722603c26f04f530160cc82e28cc709cc16382b08a3319943318518973f13941378b9e97ef13a41378bf6980719442d74c01809e2df25ffc06901e6020a2d4c6410b512ff62cb8bfb8c82154a5fac06503de2fd2040c069009a02025fcc063026514fe031853e97ef09ec5ca82b08b6719942e4455d8aba16cc12e4bf5807201da5f9c6530ab9195626d85070caa18ea5f8c06517d12f6e0c180b9013215162b386510ab514de2d285ab0a6e15142a785e717b52fbe2b580b897b72f6c03d4bed8c82178a5f5c5b704b92fa60d981e097cf1264181833a97cb01dc002813097c7025c12d855d0b67194c2d94be181260e9c0694bdf97be02e25eecbdd01711606320858097bf1604320856a97bb15b42c181308a7f02e42b5853f0b0204da2dbc5450b6d2f6e004833697b319442be4bc580c62f125ebc0630076037c0a58bd580ee2ebe05c8baf0a9d164631a859097772eec2d24bd3831604c25e8c6510b492f3e034807c8beb06640bf458d8ca616322efc6510bbd150e0b280b90b1a14ee3298568801705942c685910a76150c2b485f50172002c1a64bcd8b2218d42fa4bcb8a6e2f262c981a8978f02fc1344bc582022f0e05c856b178314fc2c08132977f04c403b8bbd8afa2eee328854e977316545dbc6530ae92ed62a285aa976716ac05c85450add05ae047816a976306cc0ef416b821e05aa5d7c6510acd2eb606380c905c52eae1fc812a975313b42a68516974f00845b6c03303992d760288b6c8b8f023c0b542dd89da2d7216dc2dd019a0b6a2a5c54b0b8d2e7e1588ba70b912e565ca85c8837706ec271454d8cc615345cf4ba78a9a190c2814ba5827a0a6a5d1c4ef09fd1466276851897172e2c2e44ba18c8a16ee32c85ba8a93191c2a485d705d12e7e32184fe973b13b42814b9b96ee00d22e9c54d0ba5170e33285c2973311dc30686590c492e5e3318b958cca16e25c9c4510a1d2e4613681d505112e3e1e584ce8c1f19243074b8d8c161856332861497171994321463d89b61864324863c8b7b19242de4b898572143a5c3c24903fd2e1623b86470c92189a5c1c4f5058a0a225c0c01d00620cba10cc1b5043207fa5bfc06901e201f25bec0690101121e187848696f70adc287433d80de0cf25bcc5e50b0718d42c140c5818a032c01a4b77836e138a5bac44b07152dce1c983c48c37194430d4b7188960e3a03fc06900fd2dbe3288600890f024c1d783608903121c240850e96d7024c1858b6a96db01a4079807e96d70de41d3836096d3141c17486570cb217525b3c4530576143a5b2c2b916c7114c28746558cca19525b0c1b903fd2d7e225850e96bb140428b864316b71994331450589ca14121efc4e509e2140a1eec3dd07be00d25acc273057e0aba27fc4e509fd) (ReplayFast.packedGroup 6 0x2b640f88aa89a57032406382d89a5307bc0f68ab49a4f07bc33f4d2580d601a451a88f102962a32691c06f00d223b40f68ac09a4301bc03488ed03de2c4268fc06d00d60b3c14a44238196009c1bd842306c100262aa85e506860cd40048078801f08c400745ab846216aa29bc53703c1044e089810b02f934760d7823d03c1346e02580eb179d34660288b7c9a2f031419e43b5876a0cf268ac529097d344e1c08d1186160d82687c4fb0a49188611a80db17dd17de1a784b10c4217da09bc18b026d163e0c58101028e163a686c0eb00fd33d667a84b09a170694175c2eb0a09342625483729a0f0f645bdc4fd09c514ce2998b7a996704f427e8cb299df134c26a8cee9a0b11342464cb387c210ac1d7840e8bdb129c65984a08b5f07ec25143778b5e17b41bb441f886a115c20f4d03967223d41a08b409a03230c571834115c933fe2d285bd04f533f61b38b3489b7136c67dc61107d133e615c8c9498eb02340478c7499ef338c13e4c1f856e307a2b7c39f0add33d63108c0885bb139416382dc92c708241018962956f19142dd855292ab25541028ab699e70f441f54cf1822e05e2677c3eb04fa33b62e0861299d700dc03b4c1f811a024460f428b89e20a2a671c5c119c533a61818cb085170a2c27f854b0c9d339e0498091094d0bee15b826305f532ae65583e899cb12d42674ce38c9e13fa0dcc24703720792670c0570151337e0de84e299bb0aec657406580ca06bc29a4cdb873e0c0c66cc4990675335e045839d0c55335606d80e51079334e279851699a309041098ccf836a07fa28cc5190c85320e6418334999b0ed429149af846208d44d74ccb806e0d9c04c4cc9883a0d32663c0590255090e1218268998b2fcc04c4657840a195c61f4cc38c5218ea660cadb15f603841cf8bc2997f024412480d2996314e42a846578cae15425e1c06317852c8e18082ff164507e611781b1040607e21d7c3af196132f64c68403131132ee0c28cb997be04d265bc24905b1189621d862508ed175e2de85d6996b114c05381809967092c10c4cb1861e0cf2657c0ef015132b602b838106160cba655c6110c7532a61ed83fa994f0b0c1594ca5864e0fea651c13d194313f42074c9f89fa0a6264ec3270929326e297850e993305bc2874c8d991a189a30cc6110c9a13fa307c3d10c32183c1f54c9784920b7a64ac5310a1d189631286270c1a191c1f584d309fd324e09483fa84cb0f84216426184c20992602c4371809303e25e80d285d7303c1754c91896a149215ac26f0569323e30c8c8d8c8e13fa615c5330a1d30161e884208bcf0924602400f80ca179c5f68bb517de003c0f04a6181160e7c31549f3803a07324f5c445086106360c6818b185506360c689eb032629820c6c191031a06544f94c2b831e063451e4337866e30ac03d4c8b807e018c06c80970ada32265ec855a990f036c1b4804302a132162268180990730ac03c446588ca0f842154c59812e31640d44c8181e2014403f4c7f85ce061c2c54c7d83220a140984c7b87c2110422e842a97d70374021836f0135161606d8beb0b0931e601b809898ef088c2874c7588a205fa639c2bb04d131c61e8841e977706bc6138bbb03bd31be1cb862a98db01ac0ce80d298d70bd42874c6989f214ac230852698cf00dc1a2836f00f2319660e809898c7132c28744c7898e143a25fc4bf0a45318606883cc98bf0bfc19a4c5d896e034a62dc1a9013231665f9859498af10fc283429385260a442714c558aee157a629cbb7023916c610485b098a309bc1574c4f96c201da626cb95055d312e1b78098989315cc2c9811b034e09ec2dd85d505d10ea61d483cc988f05dc0ba8bf4988b08942874b6196c2153a621c281054530b6184832e984b095c0d34c158aaa16640d44c07982a2fe25e4c62b1791163e5fc858f02c9196e08e865b0ae52ff601281cc97eb13242874be9840202a25f3c28105b12f961da8be386120cf25edc4f90a452f5e0ce8bd3820e050a5dfc18b02022fe25dec03f012d2ece2c18bf8976316e430a841e973f04040c1855f0ac216042cc8131034e0a045c3c2e505b12d865ec81328ccb03bc1c280a88b6301040d880970b6207e2330c55f0cbf16045fc457580ee2ef42ba465d8a5613e423085228cb72f645fc404d809a2f3a329c0db0082083c32946598bfe18ea32bcbf3012d195627e829e853b13f414b4295852a137c14e4137820204da005c08b0015194e0428be282a302140a845ab80ca16aa328c4f1173d192606c8bda8a6f019c29b4641830a2f5a31fc0e317cd18e61cb8be48c6f08cc61245e38476178a2b6c1850ad904ce0c281328c6b06145df4631810a30b2317c059039901ee030807a80ef018403b407980c201e20efc06503bd026e042809a83f302240fc4165810e059219bc067066d025e0428096869f022c1a7433580ce0cd219dc06706750ce6033833883c301940f041e380ca078a09bc063026d04d603181348263018c098434d81160d3204cc08501310276042809c84fb13a413e427f89d209fa1f6c4e707d90fbe27383ee87d7139c1f5427b89d209ea1a8c08b06a10fa627383e880fb01ac03e45eb8c9217aa2c4c6490b1118b632c862e8bf719642fd453d8c8214f22d0c6410b4115de32085768c5719445d945358ca214d22f8c6510c61)) (q (ReplayFast.packedGroup 6 0x18c44488957158e32b42fb808b1599224614682f305452236037805f0a9e15445ec859f17f204d40068005002603ec315899f03a2071a366c0c9017a01bc366854f184e29b44cf8c3f157609a415082f30ce22b1a366c06f00be00945ec8bf9026a003407d82850c56273411b83d713691af60378023004a02d40c28a6d154607b420283fd1776138c35cc28104f11a161de868508321a5e1ec844f19491a060f6867e8cf310cc21d868707b2329233bc11702b618f634785050c8a16ec2e986808447088c13445f7850a08ec65d42e1816201a4037890f0bee0eec1df82e1028a056c43388ab00d201bc0358881030a03ec03688c90192031c5e1823d047608c448888f911c2148417982de8bef01a4037808b010e242c449858f884e0702170c06f016201a44558069016201bc0358881030a106403688c907760ef41df83b905c2219c07d81471aae08f41188911098a2382170c3f907ee0b8434281a519f21af2170c06900de01ac4408185071e01b40378069119201ac440817502da143c44985310982021c08082a512220a0411e853e83bb029c1c741b182b60fe420c40b1877e0ef41dd8343016214c426084cb0a5206c40ee82e1083601b4035806900be233c43b88d11182109c11a88cb01160c0c1a685f90ae2061444f42e187c20b8421384a085c30324063806f00d601a448c840f093213f41708d3f0d71150e11e849908eb0c0c2fb41dd877e0eec1a1833f0162142429484c10362106c06580c700da01ac034826518760774463887f1212224411e863c83bb106c035806900be07741fc84750b1e08f433b887310aa21c407e80870306150a33bc0690c7a222c42b818501f6051c6ab463d80be021c080818b0a85163e03580691112226c437858f116511d6036806b00d221dc446885d0b1e227a0eec02700360d5c19741b18196031c036806b00d2017c23788cf110e246411e849903822264043818b19e902c619f834307760ef41df80cb018e01a401180b111d6241c0d8847508de0774288806900d621fc03688c700be021c0c585e311ee1484484823d186111d6034890700d621fc03688c70192031c1ed844307f6119c64c88910bc623dc4f5850e836301a419f806b068621fc20c814502b622a4432818501f62fe42bf85f30362106c2c78891084e240c222c303069906c6034806b10fe061403688c70196031c011846f036207762e3889083a7126425941b1810e178c5e288f7047a148448440b186860eec1de83bf077201b403580691ab610640a284450162230c479887d1ab20cdc23381c1111e047e0c58bc48163356c1dc83bf077a0eec1a1844509f210640a2849300da01ac034815b117e0ff423384e304d6070408f80b110ba215442b863d030a178c5e28863047a1484437411f80da01ac034889f10e6222c31e818b0bc62f14453823d0a4222ca058c26b09260cfc1a183bb077e01b4035806908ea02c443b88750c7a01140d781b110e203f408f823d04622224262887a8383031c01185c68363031c03580690046060c2e38870823f017c2b485710a7217a419881dc816301b4034805f01f606145fc85870b0217a40ee833103a622d40588bef010a022c4208cad119502c6022818501f62fe42c085970afe2edc2c1826b018e01b4034805f004602c42a081b1023e0b042c785c71119047e022869d0382047a160c3d107d2182c2d981a705820aba0e9c0fb17f2160c135863d03a62f0a0eec6cb0daa0cec28283030c86185463886cc83a708ec034805f066207740e981d90a821a5c022828d117518f604580870cfa19dc33c8c05092e126c27383d10c7922fe036806b00d2017c29188cf110e22c443684c5030a03ec47288bf17f208c43378bde888b10640a2802700360cbc037806d00d601a422288f3119e221c45884530a1e32e447e867109fa358e14f84e1081d32e606480c713d70bbc16f4445804e006c19780cb0192031c23784450a1e27ac15c82de93d710640a289eb00da01ac034805f118621f46ac88e9066e06441428cb893d7032c063846f07fa1064013801b065e056c4f58427195a05e24f5c44513d605c41c54d618192031c17782e08ce3017c142823b0ce232ea6aec2b9024e0a926adc3f51ab62e246ae4d5f8c8a16ec13d4d5d88260aa245fc06d00d2233c45f81eb11c9356e19f834300d223ac1fc83bb077e04bc036806911860cdc034806b10fa218407d8d57030a229262ac09918aa04726acc069010a022c33a8847070223ba6abcbc3082619b219bc23d046223d426288da802f005c00383369a93057c341486580de21941a18345139d2196037806910ce0cfc432412f80d601a46a4412d825e04b429d4d5586860d145984d538a9e177c19a4d51984e153c0ee862a9a9f10ec1f44adf80de01b403488c9155a07c456e4aaf80da01a44668aaf03e22b7a6a6c69502321a726a4cd491a9a21840358069028e21f26a6c06b1a92352e03488a49a9335240a5814d130935264c9814913f5351e011801b025535162228bf49a8705240a5899a9a8301ac03488871162051c4364d3f80d601a4443828511f934f62ec866a996b0aec65a4d3b8d861a0c0d286ba9a7303ec5e14d37829605344c54d3588a2114c1974d338aa61a02698c4470a1d34be037806b00d228cc476814b151534b603680691186) (ReplayFast.packedGroup 6 0x1a4036885d0d4207ac249885a860f01a40738858860b01ac0348855030a2162143c06900da217411e823110de131442f4137893208f45f78bed0676005418383050a7e0a1c14184ff0a8e190a024c06908e202c409b804910d6126c42c814500d221ac2a1c06b00d221540c2806d10ba01bc433805f099a130c42f886f135e03941d18499094a0cec0088015178512962f28bed0b062fbc0068bf88937032c05e83cd00d201b442e806b10aa01bc433805f0832113c1ec83fb10b20de41c2818510d220dc045839b01b21334261885f10de26bc2b5404988e204dc0378069009223b40ad8419092f0fdc67c82a8829f1b2c2874049892e053c0588137009201a40118025093622f466383f70ac5126e06580bd079a351c2278890892f053c0588137009201a400d802511e222e420c83f717ea0aec0e6414f816204dc0368069028a056c47888c3098623d424c8542809304dc058804900d211ec31386470b12053c0d8815b114906c6282868e8167056c1544049819602f409b80b3079a0d8c26184cd077606c40ad841907ee01245fa43bb80da01ac03488c310fa23d446d81af030a0e8c24c81eb01ca19bc2d5404982de05d415c82a900da01a402f88c3066e23d4475888f108e0e8c02486ae820b14141a485ef0c9902ce03480b1122a23c40d8815b120a106417f804907ee041405988e3025b132c28782f5055102ce0358069110a061403688cd035e20b40f580e50166040a082c069010a021c427816d112d040e118805f0ad230242d58539176a126c24b8103020a077c2a3812d0c8613fc34740b380da01a4466823100d62214063805f004602cc199839b03c2244c2d385390202225c21385c6826f02c4036806b077612940d8815b08320fdc3128137068216144488af70c5e2902357c0870c9116160ad841907ee06c4036806b1532130c2668bf5153a29d454089ff074608f407081751aba05bc4a58281149e02145e5413782b610641fb86af00de2a840ad841907ee01bc036806b098613345fa8aa5140229dc541823d03da05d46ae816f129a0a04528820f0b0a04da357c6af11232fd4365c2b905511abe037806d00d62bf4523862f83da052c33f4625894a0eec0ad841907ee02c401286250682158c0ad841907ee01bc036806b141e2b3c55684cd17ea2aec3178a6c8c4b12941dd815b08320fdc0d880b10c4a1abc5354625894a0eec0ad841907ee1892357c06d00d628345658aab099a2fd455c862f8c6a0a046ae4625804a158e31782a9056e32522a1c6d50d1a189409386ca894b02c406580bd00de12944ed83cd0986277c03789db099a26ec0708543037e22442b1850d070e249c115820f0d5d158e03789db099a26ec03689a903de158a448c03b00da01bc4d4823d06c601ac4c489db00be1414326862908f6052c0c28c270a9e15445308bf313b2026435cc37d124d158e35285050c9619342e88629068e11dc18a843b086a1a74654869e8a8701b403789a913b613344dd81ef00d6262435285050c8a19342dd862908f618d4141827b0d291296058834108ea274c252806d13560c9c24989a103da1a9434d8505087a2e12252c34108ea274c03689ab092626840f686b888eb032c05e83cd0986129403689a713ae126411e83a306c6150c23a89d08a8701b44d384cd137207bc07089d7047a0d8c064802506f60df45fa8925057607fc4d9820517e2158c31844a586f20e0c5fa82bb019200940ff84a4877702c406580bd00de01b41dd89c7138626941e6834106c627041bc84c3138a272c1cd8542877701ac1dd81451a5e0d0420c83f90c7b28c40a58a8887770eec31e46bd86c601bc036806b00be0d0401e8ae514662a2c11e80df030a01dc2a7855114c22fcc59d837d013225b2342cb3d06822cd21ddc0b100da01ac011802508260eec1a086bd168a2ba451a8a8d166a10141fe80df030a124c561868509c51af61a0806d0d7a1334446849315c607bc587488d9a5234b235ec0b10d731a94312869c801f003c008833a8777032c05e806f00d62cf45198a8b079a037c1dd8a5b020204cc2c18555077e01dc01b803d12da0e1459843bf80de01b457284cd1a410eee0b782e18382032c05e8d45079902c6037806d00d601a40118025077e02c417088ed15ca28cc59f8d550776270c1fc8419028a10141fe8a8b092606142718ac10d0b309c2a78bd90d7204d21ddc2e100d201ac08b815f016201a403782e111da01ac5198149022e1a120e8c085006e02642af855b17f61604315807703a204c2170c2e1068a02c4037806b07761af40d886cd947e052c54a46bd87760b84058806b0cee05340a58cbc8cef01bc0358a010292265a1ddc2e101620eec1de83bf0cee1a1420986cd004e006c35e832e8d9b0d14037806d00d6006c0128865147e2bcc07d8a95026615fc2c18bf30aaa309c61f8ac91632073410082210c6225da35ec0c9017a01bc036806b09261af450d8aff14ee26a420283fd007203ec27181330afe160c5f9855500ee2b7c36682a104d20804265863112be0e2463b46cd8046009413c46bd892601bc0358023004a1af45008a49141e10141fe81ed184e138c2a786cd14720a3413c46cd80be061c11d866f0c551af6037805f0d7a1b34100888d184e2b44536899f080a0ff407d8c3f09c604cc55d857f17e6))) (q (q (ReplayFast.packedGroup 6 0x17c13484c50402279c11e81508b0b035c01b806d1356017c0f780b30b0915ae03483a100d621ac42a856b06f20e140c98869106e01a4036885d00be130c266886f10be336c5f686208ad702140458837070221a21ddc137068601241b183a1077601a4143806b10aa064c065805f10b2039c1e286010c36335c315845910d2021420d8d13106d0eee09b8069068601242398858826f012403781370776276c2b58473132d16ae1b183c48ad701bc03488670b4e0e5c035898900da26a44cb814b0b5615ac249867b133e07b432045ab80de01ac4c4806910ce052c2d3819301c601b44d4805f06c616ac493838113b2335c2a78493184e267a2d5c06f00d6262403488670b4e064c1cb80e300be02142b886090789169e036806f135208c411e89bb098a277a1ddc6cd001904de00681370912122c287802700360f2419784170d9507460a580df03a104de037800d0092115406580bd00d60f341c183790d9a26244ec8193073a04dc1f8842b082601bc035898900d2219c22a8997081e052c27c86890d16115c348413780de032c05e83cd0d9a0e14493806900de219c042806b131201b44d4805f0832051431884cd13750036024806f004e006c340800d0b560cbc1bc813713860eec0b78bf4877701bc1df8b3b08aa296c217841d0d3d04de006813700d2124c26184cd11720eec4524137826e00342d5831509261b4c266888d0d3a1a9435085050876169a369c4151a8d04de0068027003616ac197838506c60124036806b00be26144d28923032600dc06b8493133a07b405981368b570034024806f00d60fe44e189850742064c4c9806d134a01ac4c2806910c2017c0a5815f0cda18c409bc4cd136d00360378069001a0fe443089c30686271a006c069009201b4035805f0b560e8409b88f1146a2ba40c9849315863494546803b03da037c03b854f0bbe2f6409a8133001a00546a8833a826f01242d5801b0d0201a4011834310c222940738473026e147620a812a826f01a4452806b10fa064c013801b065e0d8c6ac882b00da230c1d0805f0a3a143c6a3816f028a223c2fb86d1020204dc5fc8ba90b0e188c22d451d80d201ac43e882b00da230c02f84190da2051409b85f711ea2ea4474851d0da516ae024806f167a2a2c239806900de23b469785ab15151a06013801b1a69074608081d08c6303840f782310c562f0c2a7800500ed189e09b8ba88bdf126468e4519982a01da199c20f0c62307403b430584a207bc56f42f18a322e7211bc44b065d085600d8cdd0a1d02ce11881af041e054404d83330abe16a40f040498bde0c140348049042a120c24488f319f202ca10ac049060a01a43138215122a23cc19f815b1052241a10ac3050bde012431380c9017a01b4035806908fe1214340833f10ae05140ad8417118621f4452850f02de223c080886d046e08ec11888d511d2236c10a82f104d121b619f806911d6009c00d832f06c63564073806b10fa06141ca8bc290af01a40a7882911d51a060248069060a17bc31288f08c4f01242f78627060918be21b8cf28c4f01a403788ed0c4b056c43140498bde0c14024841106820d1418a806f0c4a120c3408b3e8c4b01bc011801b0c5e1a12024c5ef060a0124037806d00d61894313848308fe121442b80df10da056c449850f02de16ac51a8a5d15d20404249849b158516ae06f806f00da01ac1a18a3315ca061424985ab1581224e6aa8b3490db0c142f788638822351a42dcce30ba5215e03786cf0d9a20b6546834315151b3e54a83431531189e3138a9b0d9e20a61fc8d468d9f056c54746cd87f21a02313c06f0046006c3138b4f167e1ad61fc862f82b604aa313c6250686189c244848b082218ba357c4cd163d18be3178b370d03056c6a3462f81be01b4035805f004e006c197836306f20e146a3850f02b605bc52f8aeb146e2d0c4b981010316158a313c0df00da01ac5aa8a4d1602061424985ab15a51896011801b028a2eac037806b0c4a0d0c36646258c4a29040a58a988c4b120c521814b153517be02486d10d9e13bc27f86450b76174c35a45e585761aaa2f1c4d504f9151e1428b4a860b0c14037806910ce151c4ed80e310ca01ac4c4806d135201244cb81850296124c4cf85ab982a309a2d3c6450c1a0fba2b5c06f00d2219c432806d1352009c00d832f082e124c340899e8a8f01bc18289dd09060124182806900de219c03689a9099a16244dd4305860a0d04024854708ea15aa2c4c1ef0d4115ae1a0834313a615ac2c2c493134115ae03689ab03da1a822a3c30506820d0c2a34563873607422a3c06d00d6017c013801b0a8e27944d6898d13aa105461984931336350c1bc89a301be309c3368c7b13c600ec0d7855103820c0c4c881010a71151e036806b08ba120c4c589ab13a6124c4d081c11332263c06f8d370202126e5b08c26860f07040bc4305809201a44368305082a1b4433d814500da2174035885510520324063805f050e0c1c435839510b2061407385f7197604dc431828110de14841714307828a01a42a18858860b01a4036885d00d62154430830508c2117423f8483090a2164435818501ce0e5414381c10a1e215c04381010bc614fc43182811ac10c16034806d10ba01ac42a882900be19ec368849b10d621941ca8305060e04dc43784c510be) (ReplayFast.packedGroup 6 0x88c2b8866f0cfe32d40b8815f0d2607340ff858504a6081c56b82031559081e34a84e9029a037c03785a714aa081c55945a798862eea2c2c06f00da01ac56e8a2916322aec07d8b2300c915c6286850b001e0c12111c0c9017a088a182c30500de2b7c0f68aba8777143428580c9017a01dc1df800f07760bdc11143bb860a01bc2b84215877616141e4844d0a5e085224bc489092d16160068117190a1126143800d029a037c01c859717f601dc2ca8bf300de1434224809704020efc2258543060a15c656f8c271575150e00d8bfc8897032405e82f704d11126037806d12be30fc2668966877711c4143800d029a037c0d4428780de01a4006806b0036220407d88ab028e06145fc85810b2e0a1c1dd890d0912112406c884b029e125a224c47100d201bc0358881030a051c0d443bb88e201a4037806b1102061407d814717f216042cb80e703510a1e034806f00d6220400688ab030a03ec0a38bf90b02165c2bf8287121a039c0d480b188e602c2143c0cb017a0f341b18bf300d201bc0358881115603ec03688c9022e032402f8025196a08dc425838506fa24044858047060206cc0ff88d6836702240d98538846f00fc039c0d901310126013801b089208da007c01b004a31140e6400d809200340078073050e0eec06580bd079a1154034844b10b2150c0a2856b8832113c1f8c3d907f50eee143800f001a0124037806d00d601a402f886111da230c43e88eb0742064c17f84c3099a340c46d8499067617a419b8c47108d0a1e007800d00de01a414388ed11d60cfc4784287801a003c143815b0776012422a806f00d601cc20c83f307e114ce0378069115222bc19f88aa8a330cfc4664225909e0cfc42441db91be0cfc4714073801e01cc112806903b6216219bc0850462036c2b8422580e6003c6a5407380e6003c006804900de01a40c4822510c223b447583a1067e0bfc47884890a320cdc4238175092d0cde034805f010a036419b85708a3301a403788ed074217a419d8499098623d2112c00f00de01a411281db10cd125e245850e844b1134112447580d601a443f833f11090896024800d001e0894287848b0c4a0a1e034886510d508960358069044a21540ad86ca844b0e840c48495044a1434034805f003600940ed8837050e073404280d90a6630dc15482a30b0605141408134844b006c01282250399053e1e48cdc80e7003c03680691186189442e400f80de01b4007807315ca076c4d4407380e600f4007804908ea125c2388489091614640c4814f0a1e01ac0378a3301be006c01282bb07da0734691414f81be122c244847100de01ac0a78989099a26ec0f783ec829f056c0a7451980de265c0ed8a8a892f003c0248455092e1464037844b132d1466007806f1515125e0658475017a0f34039803d001e01240378497077e34bc26186bd1681125e0c480df019602f41e6806f00d6017c24b89890296169c26184cd13be26ec1d281ef00ee153c66b862b13b2021435c449788aa112e0ad844a88eb01cc1a2800f00de2cf40ed89da87ef0a1431a43ed829614621ddc3f7068f113420c41db82b6008c00d84970255026e107809a80e7003c006804900de2cc44e7807303b62a540378b31169a0e5c4e7815b00d628fc0a583ba83b701bc5a6815b00d628fc367847302961a2a039c00d001e01bc0358a3f152a052c1dc8b31139e056c1a385d10d1e192c282400f801e0d04006806b00e6261c0a5899480e701cc007814510c501ce007814506860d04006804908aa11d4035863c801f01cc1a1834100920e84006806f00da01a402f81db03260fb43428ae3098613346818b0f093203840f7800f0c610fb60068341068615ac0ad841507d915ae024800d06820d0c039845508ea0f2443189d288eb0fb4225c06f00d610641f983f707e3103c67c84fd05490fb623a89d28777064c23884110d1e1a1c28286450c1a0fb41ea83d117f21164311858683b701ac5188a41130e056c1e4841907ee2242039c3430682003402480cb017a01bc0ed807302b610541e6868483b70e84036806b00be274c4c389a708ea13240c98489099a08544ca89b9124a052c042863080e7012422a834306820e84006806f00da01ac0398a41106a2bdc0c9886308320fcc20784fd09f22a6402f80df029619b434786710c4e1a42039c0cb017a218c1e6400d804e006c039832f0826006c0138073001a0cbc1f8804908aa01bc035840f09fa0a9a039c00d0046006c35a8072826f01ac0348189032621ca081c06d00d22334073889e80e70eec081806900e60f244354073801a012409b83bb0206076c0c9844b06c60e84036856b0b0a19041c28381135620c44de89e101160c0c039464180da017c495891f12420de4494891d0116052c318458587420d8c22581db032615ac1e48585137915ae34e82f7099a24ac01b80d70c81076e1b1806b13160e1448d897d0312076c266898283b701ac034885501ae00dc036898100be07bc059849312fd040e1dd8049026e0e84006831500da01ac2b58475131626ac41881930d0224ac1c4838113c20c0c34e89bd011601ce11881ef01c2017c3188bef028a01cc5f681030676004c0ed853e8d3b032405e82f704d2132c63b4681862a11d41b1803701ae16144de84530c820bde17b8c6a8c8301b44d580c9017a)) (q (ReplayFast.packedGroup 6 0xbcc006806b10fa03ec452818517f10886006806900d60bcc43e806d1186003c02f8305108e08841b1837911de0e6c18188a5026300fc04280fb030a01cc06c855f0ab6160429e862b03ae04c21c4c1850cc201ca110c0cb017a009c00d8220860b032c05e801b070a0f3466e852f0092143a179c2f301be038453f84cd05e6037c037882c850f02f400d80a9050e08042bd85a3038d087e013801b0712087a179c00f068601bc03682f3060a1a145748c2709262b0a182c00d05e6003c1a0806d060a2b8c61f84cd161d0c16006803905e601dc266849311190bce1798305001a01ac2a78bd9001e0d0c5468a350903061422fc0fb17f10c16034800d022e01ac0af855117e6003c1a18039019602f422f83cd0d160d8c1c28481060a11540d8864d0c5219e423b448193f601cc49a445f8aaa1664035847109060c144fd8a37063306240d44305801a153c5ec80fb060a2a3c18bc19317f10c1612f800c85e7003c1a0806d15c60d0c59a854f0be201bc03484c3099a340c58783a3093208d4258428b80723312143c02700360bcc197422198660f32103c1af0462194c07f82e50abe16a40ef8281054903fe1078096802711441f8400f850e0034037806d001e2a2c53b8013150603fc1458207044229b40f680bd00de032c34e869b089a0f3435083bd15410a2e05e801b0152081e229869c81ff01bc0358a0101f601b453b81170cee00e402f80270036253404280d701fe157c04b809904020d8c2a18a6d184e06bc2a88539176e0c5c08e8a9507ce0cba07fc06f129a035c0368a77022e19dc5fd8c2714da124c2668a95068a2a82009c00d001e0a1c037806b140203ec08b867700da29dc61f854f0aa2167c5db8bf301c200e402f811d07ce004c55080ff152a0c6c18c80990366253453e8c2314da0194045867506fa2a7a07fc06f004e006c1978363070a02644a6401380da01bc53b81ef019200941dc83450d9e124c53681af038e080410181ff14f9003e0068287007201bc036806b01be0534103800f060a02d405b8185030e286c5238a29068a02c461f81ef147e153c2a8855917a22edc304845f07ce047400980ff03be0a2c36884170d1d117e013801b0b560cba182c287001a0534037806d00d60c1457e8a47164a0fb607d8222860b0a1c006814d01be00e4037806d068a02c40d4859717f601dc18283ed187e124c57943ed80de124c58c42f387ce0472007c00f050e037c006803900de045c064806d00d6120405882f315ca28cc22f818507da11346428d2318563042179c48101620a1c1a2800f001a053406f805f0aea06142a382f30352165c2c08c430ad902c623880b08a8f003c1438481068a15c4006857501f6053406f8039022e0324037854705ca16141f38451023a06042b9857918222f642aa8c7d184e2b1a2c2c00d050e12041a2800f0ae215d407d854705ca06140a680df00de045c06480bd00be009c00d8269098a132c65a832f16922d44287823b050a0e642268bdd016219ea2b8c06f00da009c00d857115e515d6037806b004e006c51f85719a6a318a2a3c14d007201bc0c28c170b160a140f68b4909262b1a240c00f040e0a1c006806f00da01ac59e8afd148e03ec24082e505e6151c60b448180de120453180c70046318c22385c6890301ac0378a47029a00e412f806b00de291c0368afd01be032406380bd184e2b3c134822119a208044bd8b0b012e0aac5cf8b4a84bf03ec5b0422396c230fa10fc3f5065d085661f8231175d003e143800d029a003c103850d0a16123423880df007201bc0358215043e01dc2aa8599035206140c189ee843f0ae415d80c9017a097a10ac45d0381003e103845f042a003408b8179042a14342858287001a003c10f80b10d420c1417b8222843f053406f80390192031c037806d00d62bf45238a63159e06140f6858b0aea0b94140828505b22d2a10ac28700de01b40b8821512f6257c058821f0b12259a10fc06d00de257c28680c9017a0bdc350826903da087c4ab445f840e0a1c006814d022e01bc0358069167a057c058868a842b00340b88215050e053401c845f016201b40378afd019202f401282bb057207fc585848104d22c92240c14d01be00e432b445f830a037c06480bd18b20fb410082b904bf09a42a18304842b01bc0358a33148e24e405880c900de01ac01282bb03fe1aac5118205041215c2103c287001a032c06480c7017a01bc036806b040e06140c18187031228cc50d89ef1472292410a81c105de0b7c22f8171079a0d8c12f4215840e0614035806f031229240c189ef09020b82103c0cb017a08541e6820708a62fd20e7c58101f615b40e7853c889301cc60e8c3e877f032c05e83cd056f0e1c5fa4207819602f410a83cd06c60a1c006814d01be00e406480c700de01b4035805f040e1124266825f1436257c56e8073034e157c17282e70b022bc45f3856c84bf1334037806b04be0efc0f781ed12ce28a42b88201056e155e6218c8a84bf053406f80390192031c037806b00be01dc2a785510aae2f645f985b700e624e44b3856d0c6e08c412f8281170e25d22b8c50d00de150c2258aba877703ec0994207819602f410a83cd050e00340a680df00720eec2aa8599034e0b9401c80df029a0eec2a7838506fa045c064806f00da01ac034801b004a) (q (ReplayFast.packedGroup 6 0x1a402f80d9026234e44608235096102be0a2823d032202dc07d847109060adc17f8047015e0a3c24b40af830a01a41b1837d051602bc1d08c5b10a10a2e036806900be0a2c460813110890a2e0c280fb00da01a40728c5b10820a2c428428f8036337414742b7830a01b403488c711be241c11880e507422f0a147c0cb004e0d841778cf11a5610a40d9c28f051a138a0c8c0b701f601b4034801b113e228c11881910366120c458819307422f0c66a837d19b906ce034819105de142c06580c9018e02f41e684c306fa22cc1d182b7038234ac21382df051e148a0c8c0cb017a125c1e6837b17e902de07d806903660bfc0c880b7015e0e8c603849b096630d428cc4c3116512ce03484c311cd12c626188d0893701a426188fe836703ec03488a911be23dc0c280e505ce187a0c8c0fb00da01a402f80470936227c45188a70462064463e828517ba15fc66a8539036606bc4508c231139126e02380fb00da01a402f8185093623744608c7d050a08ec2bf8bdd0a7206cc06c81af11a6211461188b6893703ec0368069066623141198382866703ec1dd425f8666097a211c5f3069d0eee0c285468707061425843338036009415d82e1839a125212fc1db001a032c05e825f092e0f34229838c856f01a4036889f1146222c66a8231031634e212fc25f092e0b82145c1930a8d097e08b80cb017a125c1e6838702f908f611e8225056e089406580bd092e0f3211ec225010e022c0428069107621342118bf4844b021404480c900d200941128843057607fa112c087011601a400d817119ba0df444a41db801e074c03481cf03b6088429980e5030a051400680fb047a187c06480c700d2008c17282e711f6089404580871226225c2e382d905be109c25a828f0a52148a112c069120a011c17f818504be03ec02f828317e62edc0d9853911b206bc45e811d063601cc6118224850715fc5fc423d801e074c03481cf03b614cc0728185028a003405881f38352061407d8c06839f003c03481d3099a13140e78917067e24220e7c00f03a60034266825f0a6606140348251028a03ec02f83a3093208f433e86a30daa073c48280e71785073e11e8499074603ec17f8047039e18cc2598b9d0c9616b40f981af0a82160c18b8c7d05e1097e03680690a32231a111c2bb0895074e0a2800f001a0d04111825f03a60c1414184cd15010a0e036830514ea03ec06580bd00be038461f82310a9e2f6418b8a9b09060f34261838706fa2fd454e8a9702e229840c58a4e83a7097c111800f0682003401c814500da074c53a894509260bd406b8a6506c6133453881f10665074e11184cd04be088c007800d03a60a0c06b80e1128d0a0e17a837906c60514141828a85eb032c05e802700360f3420b832e851700e407d89470af2124c5334283807203ec61f854f0506253c249808b060601944a14283987e0a2c2a841d384be003c1a0800d028a03ec5408c3f03de08c42a78bd90be21a9418b8c7d05e22a6c54986a70a422a741d181d284bf088c0078341001a00e40a280fb019602f402f80df030a097c24483cd06c60e0c1c3837b05ea0fb426689650ac62c6a12fc0df0446003c1a0800d0072051412f83ed0af60eec26680cb017a0f341be8305030a003407d800f00be2c6c261808b07360c0c590823d17ba15a43158285050614e40d78c4887770fb41a0803901f60eec2668965093615e455c43bb819602f41e6836307da037c01c83bb0afe160c5f9855500e6309c266849312a515ee06f8145004e006c2388483082e15d41e4832e8aeb061407d857d062e1aba12fc223001e0d040068145044210540c280df0072097c17a80cb017a0f341bc85578986128217ac0cb017a0f341b1806d00be257426184cd010a01cc57d8adb0ab60e8c11a862a84bf032c05e83cd030a03ec036838506fa2bd4261869d01162bec56d82351981088e00783430682003401c8221028a01b42ba828701be0bd41118af704be01dc34e8493155d088e06f834307da088c12f8c270d3a2af2111c341068603ec249869d04462c7217ac34106860bd424d849312f1126e06f8039003600941dd857f17e6310404b42f581f60bd406f834300da258424d895885eb037c1a1803901f6155c62782f5155d155e1a1803901f615e412f8c3f157a0bd663182f5089608042ab428786820d0c01c80fb00de01b43678a79050e2544249857914dd0a1e143849314dd0a1e0368a790072017c0f681af050e0e0434e8aa7150a022c1818cb1187d15e60d781ed010a035c613854f17b22f440328bf9066202d40f04575801a003c1a183410072051407d806f00da017c013801b03b21b3c53c83f5043e124c197895114de0dfc04280d7184e06bc6748aa683b3003c1a1800d01f607641fa821f0266009c00d832f06c6037c01c806d0afe160c5f9855500e601dc4b081ed092625620ecc45303b10cee30683e883b3003c1a0834300da2bdc0c280df001a00e407d80cb00be009c223836116a6022c1cd830302662f0c2bf85870a7217a40ec833a8ae3314c2bf4547846212c60728bc285e714a42874221801a045c09782f300d20884478800d00d621f407d88a5030a039c058865f00d201ac43e81850b2e06a2110c2f3044212c42c385e9001e01a447582ff00da230c03784c31a060e8c66c44b180d2) (ReplayFast.packedGroup 6 0x5461a0848300da01ac02f80df029a05440d681b11486286449b83a1099a05c451389ed046230fc0438bae836301ac036805f060a0de4498893f127613341d0808b042a24ca0d6c06b004e006c66e8c33126d05460a680df00721224238806b00da316c0d48c5906c6165c1008bfb00ee112c2a1815103de07c45034151868201ac013801b1866289a0a7c049090601ac0348013001e00344438137092e0544112814f107105461d0806b00d2006c1828cdd02e221fc1b1837d10e20bfc44180fd083a0d345e68164829f01ac03480130092003c2418887026e0e84439800d007e0364096c06900d601b443b805f099a21ec118856917e603fc04b88750402150a082c0b3017a01ac034805f003605c40548871070203f444188730606060c29d40b3819201ac03480250112021443c8839043a07fa024c013016601ac034800f015e01242498874809301ac00980690166088400780af0092003420a812d10f601b443b81eb0cfe10446a640b3801e004c057804900d6003408b806d004e006c01c8343143a280c69b80df0166105c197849306c62844613854f0aa2176c5f98073127a32b4525839b06060d3a059c013001e01ac1a18221016604b451540b3802601ac007834300da349c50e40af80d611d41a083431481004e007806f0166004c1a081050d9e0544110800f00260d041a180b3020a01b457b800d029202bc0c283ed029e2c745aa847f025905460078013068602cc082800d029200e40578117083206c41ec864d07f618a40ec81d2820b02bc00680b3022e032c05e81050ad60f32082c0af001a004c0a4866d001e0d04059806d08e2120c082818501be053c57c83ed0ae9053e238800d002605240078341015e03ec1d083170822161c34386230d1e1164098c11b0a090416036805f153629d40c983a1099a18c45404013816602bc00680fb0442003c08b8069003604140a3801302a2122c24484cd1146143c0a780690261054600680b3020a051c2994131907a33540a840138832045c0094105815e1a3c05780b30a0a19142dd8131092902ce057800d062a02cc0e781470d1e0414057800d039e051c0c280fb007206b420c83e70cb506b623881cf01be003411080af028e061407d8bf90b02165c0d682e50551073e11080b3062a02bc007800d004e006c0e7868f0d1a13bc27f86450c96193430685d10c520d2401c81d30092104461982870d0e0de463d868903af10dc1e883e883a703ec345841908f60f9c2b88316839f03ec08b80cb017a01a40a488af060a133441e88a319aa054420c832707990546034806d113e08c4042805f08e2125c2418d4103260e8419b853f0c460a04142845b114e14446b04131837e34ca08dc645086e0f4419d41038a9a1452059c00d0166051c05880e7030a07ca059c00f068602bc0068221022e01a40598103107a087c34e8419114603a434b806900da227c11880bd003602a42498201113a01140d781eb038e16742d08bd10b6a077c12d828105ca0a92081c0b3001e0884013801b186601a41a1883d070222b4181836300920e54034869d114603a423883c50846180a05bc55d013502ce006800f044202bc05983f5007e03ec042834300da01a444f8493025a227445181af046207ac10781c70b3a2f44032833103c102ce06e803f012a0d0c1dc806d00d2017c013801b065e0d8c05b837f0832124c44f889d0206142c2428c631162228c0c981eb0165040e1bf8117091a117418340b7804e006c19783b908a6009c00d838b065d02be007800d0442074c05780b702360ee403680690262040c44f80b100d201b444f8185028a07ca098c415001e003411081d3015e02dc08d8395028a03ec02f84130262061407380b117f219ec36885810bee2f0c2cb8231035a15242824131804e006c1978363072a03ec034805f115a022c1818493113a01140d780190bf20d3a08dc14501f601b4034805f004e006c0988085007e046c48988cd115e0e6c181818501b205441b1832f07ce047469c857317b214d40eb856c823704c418a814505ea0d8c266811a8323330c23e411b807e021407d806d00d2017c0c8889f1182232c0c280d900e60e6c1818c5b18aa157c2ad8561087615dc29e85db0c56166408d8271069a08bc1604191807e02540348151114622b466a8cc50bc2336c28c4151807e03ec1c44131828a03ec036806902620c14426883d1082022c1cd84cd07762112098c069115e213c10f81310d3a238a098c06912260e6c045806d119a051419940b7815e009c00d80b708260cba05bc0af06fe02dc11082f7019202f46398c62816f02bc1c081d300da01a405b808510822114249883f03d619ba05bc0af07020d8c05b81d3001e00340348131115e228c41e839501d205440c9818b1162163c4454151807e01a4036889f0462017c0a8820f09262272098c0af07020d8c05b81d3028a003407d800f00da01a4098884f108221141ca83ba826306140a2800d01f604c205bc37905e902be0e98221028a003407d800f019602f403481cf03b608f412f8191030a02bc1e6836306fa02dc42481318cc208da05bc0cb017a0f341be8363030a03ec03482ff008e02dc1d1828317e601cc2618852816f032c05e83cd06fa06140368069016e2104422823101ca34e205bc0cb017a0f341b1818500da))))) (q (q (q (ReplayFast.packedGroup 6 0x15de45c8a0b15522ad455f83f714d1146628c84fe8aeb33b40eb457398260f122b8c45504bd15be304859a8acf039c2b3456d8e92104c36c456b8bb6156a292c5290a49158e2948d0e834b069440b4435887610d4409455d877a1fda2a6c473165512760ea849c8a93033c1e6454787c60dfa2a1c31b077a2e640eb4191877a064202ec05d16da0cba2a0c1c305c9112621e81d88873112421c453f970a13fa29ec13d0ca9135600f8033065d10e621c843d086a1ff221cc7ff0872203a123c4570eb504be097800b1a91088e26c84d5048d029622980a5044514ee21d8437103514e639881c30ed514de27787ac8a6b095c174453390360f4440a452186861ca228fc00b0d050a1621b82848a3313b427884ef0f950b86019802105c1143618980348a0704745dc81a88a03170427ac43d0a0d12ce32c8d0889630ef4684449b824e060224bc1c304f509b60e1826c89171f043f282c510410ade27282b6890b121421a843d100d12164058439103911fe1de847688f711ec3eb84390fc511ee21a843d0fa911e63bb81c30e79110e22183db00ba01641fd447584ae2da2225c54909fd10a61e88428889310dc21f843b1005069621b843b103906460d281908853139c655438987120f7a136c26d04f5108e0b0842c87df00cc010830b05c10fb61978494877f0ef459a41db99de076a1ddc3e119410e361d383b3099d0e261368d5e870f323423c437f89f2138a194c44f0652324a1bdc00b0d910d3600586c68677002c35d433783320b7a199c0a705f70aec22982fb042b143c2658214866300bc2e343078232140a182c4f5058a145a17dc0a70576114c13842f7972a314217ac2c3173a2e2c62842ef8ba62e845ce41db89fe19142dd860d03b50b966af85048583191428242b78c5a169432285bd0bc613fa156c60f051d0a965898a7f08e62c52147c3d1083d0a2e3c6878b0f1e1e443c9828787a2107c2768c8e850b0f446028b8d07d10a0e1f2813f194109c65fa838e84bf14bc246425b856a2e542a942478c320fa211ec9bf1396144c4e4422589ca139c3cf407384c601ca111c32b071d08861508294843b002c3594215892608aa103c3ef19da09fa0f0c00b0d7d077660c851683b70fac26c827c83b313b428041d3981614120e7c0d918b103fe07280fe8013038c00441c792c625520e0c0850c41026e020809a8363037462541af81ba319a0d6c0e70c7101260cd8048832b114c0ee41518a620bea0a7c04b1a1904de12382ac825b07c4065410580220cd2081c4e10535032e0a6803918fd005e00b853681670edc0d0852108dd02c60aa8d1a815f1bac03a8740810713b408140738a62133a024c3b1084e11ba022c44d0576326a009c2ff072a2fac2af8bed0669003e0288bce801b03c4041400b80d601a4009800f0092002c006887300d6032c05e8343008a0f34501404588a62fd41a1806b14050036005804900260884007800d022e0114039806500e602c410f8387015d02c65fa8363029a037c1a1806b0196031c036805f015e28741c0869d0a1e292c515808b07360c0c1188c3f0a9e176c315834d030e062420d8a3b149a147c2374073829a037c1a1803900d6032c05e806d004e006c1e680af143a0cbc1fa849318c6284451581ed035e309c2a88bf30b3e03fc0e38be91279011600580490026003c0068117019602f4013801b008a01cc1e680af065e0fd40c04073801a0114005811700cb114c0c0404580d2004c035800b0092003c1df80af110a087c0588c6310f601a4035806d10ee124c43a81eb0d41002e0248013001e003406580c7017a01b4035806900be011418a8341008e11d443b887301660f3426684c306c621ec44480e504620e8c24c806502e20df4438888301fa060c005841d0ade106c443851108dd0196034806b00da21dc266887b046221cc07283630166143402f8839071a19240968871026e07042138886808b0884024806b00d2004c007800d019602f4032887310fe011444283cd060a0d8c1bc8839110600fc1cd830300e602de2ad80ab8bb60d3a022c069002601ac03688770442003c006839501ce124c43a8045035e02ac43d8231016e20e415d8104816f02c410785e48157143411140658a1a01ac08b806d00720d0c05580af143a124c50881ed140634dc06f8c270a9e15445f9806514561a74225893d0402025a032cbd100d601b450e81af0462078419880ff127a05c44f8808701fa0192055c03900d6032c05e806d079a0d8c0558305029e27dc49684cd0926035c4fc89f503e2083c11880b6829f01ac18280cb017a0f341b1806d099a124c261814f02a207b40f88a1482a3053406f803900da01ac03b854f0aa22f445f98073126217bc4a0414f829a00e4036806b125e281c2248a08815701ac064806d13fe28640a684cd0986289c52281ef046230fc24c854f17a22fc468e8a2104322832024c0130442003c0068049029e125c1a0803909060324063806d00d6054405a80ab032a05340c38189148628f450f84cd09260bbc16c8a2d14260a040f78bba832b02ac05a806b0192031c03689ff13ee281418284cd0926065449689f913ea27f40f782ef05b20a045dd8145040d05461a08039090601ac036805f02a227fc4fb8a05060a13341d0892d13f2021406b82310ad22fcc24980ff13e9) (ReplayFast.packedGroup 6 0x80425084a7095a04ec1da8cdf07c211fc5d481dd0cce19ac30685d90a8214d43ef81d70fc9150639b81d70e6511fe31085410a0a1fec3d7874104ae070c23f45418c8a193c30685d905d2095c29ec73503ae1ce228ac0c1017e0b7a08dc11b002d031627e853d0552031208dc057011a046c1358515064609dc10e834d0a82092228ac2750402338406081ff094d11fe55e8abb068622da0d1c3fd080a2dda08dc53d0831005e00b8057023603b4054838104d20904253413b894e12e40ff411b802e124c08d8cad06160e0467080c31a260f6c67080c1017e0b7c05e845100ae053c23e82a303d2068c09d842c83470a8c1ed8451011a05c40b4850f006a130425181f519be10342bb829b0dda1bc437c82f50df504ee16f814f0346128c09d81fe834712b40d1447d99c202f402b808d085f341c13bc27504ed100603680c90b150dde02b866485bb103420084e28347101c2bb829b0dde1be416e86fa82bf0f8420f413b880a337a08dc493002e023425084a70982130c25b84b903fe00941bb8453193a028428780d302e205d40de81b903ea046c231825e823712b408d842f083204ec0d182bd02be067c5d483918eea115c3b8419f81060e420afc77d0e9e31445c585048237053c0cf846902360a8c0af841886ef07fc0de8033005e06e402b814f19c20cbc05f845105be143c0b8837687231d7c3a6826f0bdd0dde228841307b2341c20882a90862050c237857707ee0a6c37b86f508ae1bea14dc5eb0c3d005e2498016832b0654251427784ee00d214bc3ab079909260058698847b145428d84f305861fb210bc5e30f5107f627f82e50c9a1e5c314847e818b0a6c062829681970ef423e40c58492067416f40af968e144c59540a7877a0dda00bc057014e16dc15d8315029e128425185af0b1e0ebc656830b03ea085c0dc81fd08a22fd42f880cf07220ec40628c97024602bc20982a902fa043c2bb823d07ee005c57688f5162e2cbc54881eb0195005e2898b2916562c3457088e9150e039c11a849903d6005a1fbca3715d62c544798b2d07ee2a3a057c12308a2104c154817d0226341c0b0810f0aee02bc3e388250f52194415f87ea815f0a9405785cd02e617ae0f881eb118502be32385eb0a321fec40680af077a0d222f8ccad013e0aec0468d130be20dec30c800b069a1b0c35d86830586342a30cc413195917c622880d302ce0fe40be45b78576028c223817a8b0b13f41f2827709c514ce38884570e25028e15d80a308a205ea0b9c6190e49055e21c85f10fd1046e059846f033e1952051c2bb0982143c2268433032a07ec0fe81e5098a130c25b849f012207d42568419014608ac0df81cb092605cc08d815708420bdc2d6853288431e9c3d184570b6d055e20c8ba9057a134c0ab855c83bb146c669881f08ae208a0abc16102ae108417b81dd09e61eaa0abc1570843096c2d1415789da077208dc4190236055c2c28313084217de3fd831b103116163e887db06361f82210c5050c8a185c2e5831308ee1364135854305b61894269855d02c210841b4836512e115762ae80d30afb04ec0d1455d81ee05640bc454389fa2e920abc41902ae056c151817909fa058410f8337053e09ac23bc31305ca161418d87968237046c189896b19fa2cca189c79b0b42203208dc41902b605e40b0821f0a0a046c32282230b76154c3d0421f84b61eba08dc5050afa046c2c2417388de100c1fe80c703360c4c0bc81210069028e15d84c10a1e113421984b7032a07ec04881f5095a027c051821b02e612541f6831517c6087c18680d30a861154202847709c614cc13585f68a87106409d81a30c6a0b6a23bc4770a0a1fec4108819101a150c41244778c8a1934306862908ee075c3f9880108fe205a23bc81d100e157423b427d858609bc13e4635994610620eec2c303ba0aca319c631060a199c2e5863516b21ef2182c3050c6613cc3e446358b9618340eb8b590f8118ce16185168c630b0c5d446278b96183431281d716b21efa312cb590f8517c62d685f08bf317e45ce86450c1a075c16e87b28c431fc43f787e10fce046c5d1461f95b234a446d461996b21c5a307c05b025517e616e87b084fb313413e45f788aa17be16182af1832146a2d6c7e508ae1fa2299c4390a65169e3e087bb0f7a1edc2a187c48a67020c2f887e889a708741bd82f7067510ae2e38178883f111c21542f78aa60b0c17b43b3858e2cb213dcab7173909ce13981d51705065615d8195098a089a0cac493039206fc02284a70766024c1a584ad057612e426084c3098a0ebc2878195045210cc223845102e6027c1b0802700620c44069827b05b606846368ca084f7169c22a85ad09fa138c13585b70a6617bc041827b0b722d6c30a851509a613cc20f881e8be31f643f287df0a861f3a2f7c2e5104220343fd8543103117962cf87f08a67178c041853310362ec42a945e385ca20922dbc5b70bc6020c3ca879f0f32150c3d145e38f2e1e943cd85430f4116de3d380830f5116b613c85ab880a138a2d3c1a30282068c13c840d09c5168e3c787870f1a1e243c584570a85168613782e48b3f154c2e0864f09fe2e7427787ee8b3b2adc27f458f889a326a2c5c06b018e0b7c14a4589855629622c2c2e50f4115f617287a48af7104c36f457980161aa200bc343002d)) (q (ReplayFast.packedGroup 6 0x2845ce86450b960a1c21084630142090c19d84c5099a128c0528091026e09dc0624287898a128c25081f506960a2c143859f18a20b1c0e1870c8843108409d83ef098a0fb4251801f048207fa29bc2630a6d0a3e0ee86670cd6185c2ec85350e660a3c39b4549899e128c1e680c103fd13461748b690baa1344419882f0b9608241574543817e1522092c12508a6111c284826308a2049422984470a1214de0a881b3027514565868969041e2afa07bc0f701a513fe3fa881f0e6e204440287c106360754577442b819a2f1a092c4210249090e28a8242824b0284229844705f1007600e8125085513ae3b78c050ee5139e26284a085f3125426284a109460c2c1208361018609a2050c2b90b1e14c415c8b93014106c602181b0814314c415c80a10a1d098e23e81b302a312dc1c684a08143005c05084190572098c114853105f2054415085e70917056c0bc410f832e043c0a1442199a2131425141998332171a050c453088e02841868421198e049421ccc21044d1086223845301420ae4298801702f20c342e3819905f23344113430d805e27ca050c5310572028428742e5861600d2171c30b059b0e341b0429b8616125209dc13b0941028600b82b90142111c229829b059a04ee09d801f00660fb2166c01705720284223845309420a6e1f7822707da0d8400f824f81a207fa113c4a3094e12dc0d9c3ef06c10286131822a813f17dc4064055902a202418d87f8802f005c29882b91726005c29882b900aa33e42198447089a114c24a831500ae32b41978b810066009c186829b013e098c11382f903ea128415e84ad096e32fc166827909c613ac05084390b96183462880bc81432ea428b84210cce172c62840738eea1cec0e187a680ab005c15c858f184606fc00b85310572028467c8433088e114c02a809f04c6054417c807303660a9a039c24f057a054415082e3019e06840ce83cd00e612b425383af081e13ac17283e50873171432284ff0f5e1d044138b910f990f962dd860d0aa602f43d0879706361e6a172cba90b6e108212fc5750aa5093e068824f079a01ca050c0170a620ae45b2850f088e01540a880a108310936188836080ab308c02a81cd0066139c25340a180aa14c404682a1014202a413181c905f20f8c1f28bad0069028606080bf01da0b8c17c4017802e028424a41fd887a0b9429b81fc8143308c12680a108a205ec251424d8142114400b817507e1055e0ab843909160b143e284570b4d08962bc82490a6a0cea10dc4ad0945028600b80a10929068e274822481430284226821b00aa073412681a304bd09361e48cae83cb04f42a18c9f049a0792299c1a308590286050821b002e125402a8447039a308c25184c10a1e05c4170c1a304c9091e2cf828a832306440e182470eb90286170821b002e125402a847d0696139c22980a106a614ca143c7590eba0a1c3ad453380aa06fc04681cd1846009425184ad098212e428780d302e214cc15e85890516167c2f285b783ba2e5c2a945898b122ea40ee86670cd616ec2ec85530b571d3429a87088b131534282877d0e821ebc2bec5350bae154a2a6c6450c9e16ec2ec82e90aa61c2c12b874e8a6710640d1857c89cf02a4061836088fb128425381b502750b8610d801705c10d7e1af84a088c700cc1aa829a882f0a94173854c876f059c216421b802e125410d81948497002c08d8698840f199c334860d0c8e2e742a041e98e76115c39b41918e42115c38f41738f2e0e243dc40cb8a0a191432685bb0c52154c065879a825b1ebc1038818814f154c3c94017802e080402b80a701da131405483810941029e249801704020ddc0a780a70a5e133c0b98cad0702338428a849f0b1e05c40ba84170552139c096858904060aac529412d95622c0c46a8a7b025a26c20b9c01704020ddc053852f099e129c226801704020ddc12f83b700ae023414d824b004a00cc208832f0142118c06940bd8f42075c3d240a78926005c1008315029e025405e8cad06160e0467080c10a2a11f415181e90236029c0b980a703ea104c29986d70e761c2439187290e5a13a4254843d032114ce5ce86450b9614cc38686ff058e3142299cb5905ea1bf223ec20108f9148616185350b920aca0b9c4e7058e0b0c38640bd812a0c5400b8173064e124c05e82a3029e080467080c103d2046c053832501860cf405f845105b60ddc14d802f094212b40bd8171187616bc209814307ee14cc1638b2b175223a42908b28814f1cf4385872b0e5e13a425480a682e705cc25344e7960e2afc1018b0c82e702f415182db0926005c18a814f03ea06e408d81730b561c54399873b0e121c8c16384e708760bdc6288b0d0b9e084428345ab84020a6c0de82a3029e06e408d81f502e616dc0af83e10b5516de21784ad094110be31885f8853704ec250417382e61d042e686470a31046e14d88b91a522aa205ec11b011a015c00b8201064e338405e8325085d16be1ed841e814f10f4053458b886a1c822bbc1c30625046e00b8201023604dc2534539886a1c7223fc4ed173a19142dd82c305ea154c101844a886b070c2a943b58a0a191430685bb1752020c1da843503ae0b0c3f144358f3a14e42a943b588ae353c16187dc834b10d40d2411b8236005c27e820106ee015c28a80a906460af42498315029e) (ReplayFast.packedGroup 6 0xcb40c6850b037508963c8875f0fd21f6406284e9042f154c254850082f7007c092801702f6071e1938c9d03670e3c26184a318420f64194417b81422e7432785d9003e049400b817b092a089407bc47d012606941ed835d08860fec61081cd024e128c60084c5098612e407b82e0834b11f411381b3036a093a0c8c495003e04940e3417b8142005c092801f02f6064410b81a50945085e5ce864f0bb207d416182f50a6a1c1c38184e5095211220ddc439037506360c6822683230c5400b80a1024a007c0bd8b9d0c8a16ec32384e5042e0d2c25084ad010611542d7847b0b4a12a43c481910aa5085e2dd82170b161e3a10bc5fb0b7608f42a981c30e36085c38c423d8f121e1c10bc43d096106360d980d1019e07fc01785c702fd05ee0c6849502f6142c0f483db08860fec0e681ed82de14ca0f4c22719a2098a0bdc17b094630840948180838f143c26084a3184204a41f8418d973a192c2e88315031a19142e582c31752071c256874b03a3128c0fa8c50838f0f9c5d48d0b095a15b425181f505e906ee17c82e2831b1d5c3aa86f10eba0ef41a4807508261b6a066c7790ea209cc2e2854b0b9619ac5ac830503ea086a062c79103861c8a027c2c30a69009618d8794803f00940508125002e007c3f887af0efa20644128741038610ec12b804f019a0d2c1ab8553104216e42df83d10c2a184460283eb02c233c2027c7fb10321df40d18421101a027c25483bd009e0d2c25084c302f617b455e404f877a10ec32c8372803f049400b801f019a013c249838f099a130c5fa84a3018a085a052c5ad07661ed2027c01f092a0cac092802506c6028400b834b075e0d5c1a98379009e142c0e380a5099e12b425c8179083205641a58117031a024c18a834d0832056c090826b03a211541fe8405047a06ec08d820683a310641a6855d03da0af42c4828f00e506363b687750ee214ec15640a5862a10ac12284c50486320423784a302f207d40dc81ff022e00bc095824102f2056c0a980a5031a07a40f682c30c6628bc5438969165223a45708063074607420f6c7910b5a1c8c0e18ac483d3294c4478a5703da07a2120c75f04fa1d320e3c3570696125418a816100ca131425c849f066e01fc0f4824104ae0b0c0e38b0484831f7c14287e483d31ccc142873680ff1db4142877080cb0d5c25180c5048210ac19881fe809f0d5c287817b0996128c0dc817f00920194084812b0332171c05f819700fe056c08d81e907ed007e01280a1024a005c210801f022e05740df847d00b210e4610835d094612b426184b9009e099422a823d0cce19ac2dd85d904fe1e4416185aa82bb0a0c09d401f824a108401280a1002e007c23e81810a16054429b84b7098612e424f8179009f024c02e81bf069a058402480f7009e2df40ae828b05320154152825b040a25cc4b8847312910a66584896b040a2c3a145c75f181a1d3212dc25b0f2214843844287964e2cdc2898b38803f04942108025069a005c09d84950432024c028801f0302142c0a884630a6d0a0e24a805b0431089619d82c3044909ae04982e484330a6c1f641fd84ca32cc0b08753057e0ac20d2c4ad0c6104de16182b0814b13f420c8635027a13842458298804b049400b8025014a033625084c30715029601285050c8a18342dd813709ca049400b8357014a03340d281fd04320c541c784950986085c2514219817a33c42e941fd86ae0d2c30b860d0b9616ec0b080c509d6130c1c78315017a154c15a820b0c590336052850b075e00941ab80a1026e049400b81fd043212b42618083071e11540664219899e128c1bc8495042f308402c817883fb02941d7802506ae04dc0508125002e012406284ad09860e3c066c315085e0ed41e78634818b142c1ab84cf09460de424a830d043203342e340a5875e00941ab83550126028428286450c1a049400b817b17ea128c1c780a503ea06e418a81fd042e1884313827702fe0124062421786ae05fc0fa834b0a0a19142e58161194e085a062c2830332031210bc2b5051507f60f0800b03ae1b02012c025006600841f781cd027500960928025094205ec2f6813a804b028428286450b7604dc0928017079606cc0128479037e145c28584b7014e130c25c854d062615242ba826b042e07f422a826484d709ac143457586f6024c024804f01ee32cc5be4549814e0afc2a987848a2f05ec0c084a300b2308223cc37b0366024c0928017092a0fb400f805100b6060428584638a92130c25c80f702f1059e23c8552804b0f2c0d980a1026e049400b84630a16059c25b84ad098612e4041845504ca020c22a81bf0126058402781cd004a03dc5be8cb30a0a190c5ad84ed0a2e191416185cb0b76198c2a9877e89cf154c3a1404f8036013c07b44b78a9206d425141678a1606cc049849507da007c00d80510a9212b426184b90106115413280f782ce03da231c125002e05ec2518463184201640c04463824a005c24a83ed00b606021e5c0d1096e128c66783ed003e07fa163c277050f0f845bd4137824a108400b80a1048a09a41e5838f062a0e2c1ab8287058e090c12284c50a0a128c32281f503fe04dc31381bd01890b1e1438251173a193c2ec8c1a848b090412284a2850f1084143835709cd0a1e05082870f261c943b08505038619142dd80a6850f))) (q (q (ReplayFast.packedGroup 6 0x28402780a3075e01942648493009201cc02a880d104a1fec04f83be80e718d427081e480ab0b6c02a4049809205fa02ec01700320aec012822b037e08a40dc801d014214242198447089a01cc0278151014600c418883af05c6133c2a18c970b8e11bc0bc811700ba18d402ac2a300a9017604f812c80ab055c14384ff165a115c02a40258142009402e8018804b125424980190576005c01780a1088e006400b804f04320c2c012401d803a01d400c81c9039606fc22982bb0142005c0ca827103ea024419184d3006a048465a407588a6006415d8017005d007600c80170576028400e802f00ba08a404881f50392072c0df858f0a1e130425084d300ea01fe1af83e1006a05a409081390226045203ac34b048e141432283e50b9605fc0b08ca680cb0a8c0bf84fd027a0cdc0248d6280bb084c0ca402f98c608aa00ec02f0142111c00c801d009e111c0df805d075e13b40508433088e11340df80650a12068c00c8017032a028c03981f519a2133c18583e306b6150c2378b9d192e18d432282870b3a172c5ac82c303b21e0c1b88968803b111c00c80a1009e005c24a844706160d8400e832e805f02842198447089a00640178495037e017403a8065054613f41f1813d0c6212b422684470a1206540278cd1075e0e34267840f0a8611ba03ac0a1002e006401782a3092a07240e58585088e056c0bc808f0b8e031c01a4073888e14240ca804f19a20b32032c27b0b4501761f282c0805f02842238019005e0c2c027402f8142111c00c8017005d013e05184a0805f0cbc05184a1004b0d8400ec0cf0039007e22e82648033009400c801f002e00bc1e48b7116ea0c541ab804f10321df43a087af1042070c12f404f809e141432285bb0c1a02f42a981c30a79013e3b781310ee500be00c801f024a0284210802f062a027c24a81bf009e11dc137874e805f14bc29b807300ba00bc3f8877d0e82095c0328b0e80e700bc3f8877d0e821ebc12b81c3156a019620a82a8805f00bc027c1a30a0a19142dd817b0952074c21f87a1086a1cd2017c74f0ede1d843bd826f09de2e8c67b86450232172c36f845d03f9006600c80258822007a00cc01f002e006424a802507922dc2012c01f037e049405081a5005e013c0328073058600943cc81c70e5900960d18075004a1e7a03ac4a90aa6071c2e08c570e6501ce3ef87cf06361f62032c76d0ece0c6c3b1404f973a193c2ec804f00ca11fc16185350e0a1c0418d870280cb09ec3c5878906361e1a027cb9d0c8a16ec2738167031a0c6c2a98744805f068c01781a3009e0334032879f0f321c2416184a9087e11d2032c3e1049d013e3b6874d0ece1d7c21f8553049e16fc1e78cfa805f2e7432785d900e604dc027827b0365006600f81250142005c18a807506c60f241958b7506960d5c017801900ca1e7c3d1879103ae0b0c30985d90b55019603282c3038e1cfc103854119a6182c25685b303a101963ef80c504be1f9200cc1a30eda1d343bc87710df21ab4358807f09e609bc21b842907a2075c0b184ab09b6184c248848f0b8200640e28552805f0f242978065005e133a032c4ad0ae2020a017c3c916ea163c12284c5094601940ff8179005e147203ac315003e14bc09280a1002e108402e853702ba04ec10c80510696068c0cf8075019a06ec3cf87990e120b0c254843f04ae13420ddc2c30376071c399843f0e59071e0e1857c83770b0c0dd872d04ae070c5b48953041a0bda0ddc4a90b4a141c31d84d10b7a173c2ff825304b2154c62885b106e903360d187910fbe1f64062826f095210fc67f40758eda1d343af86f90ec603340dd82a90dba01d408c8860837705e42138cb2833f2e74322864f0b7617640398137009e067c0d9c2c30a6a1c1421f8702833f0b0c2a982f50323080c174404f973a193c2ec81d909520644027870283232e7432285bb0aa6082c17a4137973a19142dd813703221e2c21f8788832314e421f84350e3504de5ce86450b76076425487d30f121c6c111849680e72e74322860d0b9601cc0c8818d087e088c1f483cf026e1174211418d831a1d1a0c8c749031b0bd416181f504362ea20b3c5a10e9101ce3ac874305de046420a86da803f007c092801702ce12540d9801f00e60dec0b38495061a04940c6850b0bda07a404983ef07b6110c01a81ed07f506360c8816780e6007c18a8327031a059c41287410f5e203427481c3042d059e0c685050c8a16ec0bd819f02ce1ea20cfc4e5095210f40e9418d8efa1da43bb86fb0eca14141de864b0ba20d2403a857a82f71e6c2bb872e81ef080c6284073803e049400b81c702f60d3400f8125002e01cc07b849480e705ec1a6801f0142049400b8325065a08940c684a7094211f40fa8091095a13142618073047a06ea039c22500e607740cf40738f4e01cc17b41dd8586089c0ee8d3d0421067e1c8819e831b0d34112832d064a0c541a58093031a0f6c0dd82410f4e01cc12742418586090c274824f03861ca439683bd0481093e16182f7181a154c0fa81610b72128c2168b5b095a115428d42438f2a1e642d583bd087a17542fd8d08848312a421e84b2847b0d34161823c842316ac29a82e909d2314439682110b9e13d211ec413058e0aa416d8514844f0bdc38487950f32095c1de8abc83771be416380cc831b) (ReplayFast.packedGroup 6 0x72209bc189027104be2368bda82530bcc00b412785aa12f42b141198882143a081c3e10345034e01981fe818b051c09b405f8a5212d402f8214815f099c5c7405f80be02f2053c0a706ce0d944b540a796660dbc4b740a584ce00960ab80248017002c10640a3801604a204dc00b03ad009600580248107002c5f0401980160062037c00b04ed01b6005826080d7002c0694035801600d2034c52916cd017e2508127004f13741268227097d008e294816280370bfc18e400b84920d34013800b00be0514011801b054e04ac097400b8016017c35b83df0c8a16ec034857904da0872034c0690a62050202fc02700be01a400b852d014e01a202fc00b028a078420c805f18d21b2410e84ed0232216a02fc00b00d20af416786c909da0bc422a81790d820c1c10e40278a3e105428f817d00d201bc036806b0016009c35b82a1015e03140818ca3057a087c36440278136002c013801b07be19142dd805f043a09b4354815b196a0cbc111849480bf0f7c32185c30c9617f4322860d09e2078421d800b0ce601bc035805f032218bc1f586c109ae13641ea83d301461b240a884550a7e029417880830732039c16482cb038e2f0c5f6833514650546278800b00da1b140ea815102ba2baa0c8c117025d05f6209851e82f301bc03583ba82bb144c144413d872a0cd2064c2bf03222d62063c17d19ba05e2034c1bb027a0d34005869902ba0cec03680690d8a13bc063828d0192112c0f881eb1189032609e800b0376031c14684df06760b0c10a86c8818f06ec005833b00da01ac06382bd053e13ec16186c8818f0d34005869906761b145d186450b9613bc10e815d0192031c0368069089607c40f588c505be09bc15781f50179057610e800b069a057436241bb854604f60978117069a008c00d821d027a07840dd812a827b0cec10e834d001610442098d3b03b604f435b41db80da01ac14a82bd05d504f61ef864f0bb20e2417681bf04a204f20ddc1db0876105404d417b87f2183a097c06b00d204ba09ec06d00d2092a017c2d702790096017802503b904d61cc83a5073e2d5a02ec1bb026900460bd801100b9089e21283b1049906ee1d181ba803b033400e8224827704ec445818510e1089601c80df029a01da111c1bf0aa5086627c830904320cf2110c0d719d5087e22a82f0843708ec11c8ad482c712d40b1421988d63332105c1830415047e06c811e842f0e6c22241b386ca06ca092c395024908562948c9084230564026412181ae04820abc4f902ad05ae0cb816a80270cfc009401987c20062106c0591735082e06c81a8840f186468d401f890e007c1d4410389ba040a101c05b07f22e0409541fd94e6285c0a588c2825304a41fc850c800b0e5400241ed830a06a2017c025027a00ba0f4c3a706c1079e1ce8cc883cb12d40eec4f90a4905a60ac816883b314bc5af41d7897231720e9c2bb02f9074667c82688397039c63741c988e6116a03dc34300f5061e0c48186838f0e6411f8bee838b0f041b184870387106c22c405d80ba0cd2092c33f18bd038607081248377161c2f4833883670e4c180834e830f0e5c5b740e3830e08cc3154089811208e45f7407b81c601ea074c0e9078d06ae1d18338834b10241ff84e2834711a422383b6827b14a409e419f8abe160403a419583162eca0c6c5990631060660983c282f72f0c02e8173802a0cd20b4c0f30099059e5f680da806300cc018827882c7119c5ed415d89de167202ac0e300a9055e2358d1482a313dc24e414185762e4a09ec4f908da149a09dc18b030621ca09cc473035504de07d81850a05049601d81248263337c0ff412d8762109c688412799be0f5a092c1f100ed048601b8078823f010404c411589f2148c233811387620d8207fc19308bd036e1cd83030669033607e818302c9032e0798483052d03161508d1e817b12d425140af80da01ac11040a788a22e22052c43b070d028e27c806f00d602861f08467081d027e461849911d9026e00586c2812312d4250407f807e03fa004c395001101d60a3848080e7036c04d406581b22ef200fc441003d017603184a480ab0d1401e8078800b052c00483430b0604cc00a80051905013e043811e80931134024852b08c21232024c4c30cb900be25d8c0e804b0b4c16880d28033111c00c401d8b1a154200cc41f086211940cd80d2802f006400b801d004a0aec193845104e1009600c82bb0b1e005c0508019057600740128049092a07240e5845118ea00bc20083dd07f6048c01a850f0996130411481b9009e17d464b404f852a05040bf835f0b8d0126228849b055100be00c8025092a06fc050802f09a607d40ca402f8032005c15d8025092a07240f380a1003a31d40e581bf08a20f741fd81170246049c040803504f2143c27184cb09921304204840d080a08a40fa835f05b60a8c0bf83f702c2012410f80af014a00bc1618bf70f29012616d85190c8a16ec2e5827f009212143d48173014e105c0654049815e00bc3c08787058a0aca017cd031aaa144c474402580320aec00e801708a2085200ec01d00320aec00b8025005e06040bf8109198d00961a3801d802e006417d801700320aec02e80250456072c11481b5012200741a6850f0092130403f404980ba006415d850f002e009411481fb0b1e08ac0da81b9003a)) (q (ReplayFast.packedGroup 6 0x3e60598ae301d6256c021805915d20dbc09285e117e60412059c05915d202cc1cc839501f22bb2059c05915d2100c2038a170166230c03f8a728167046c572807301aa03c456c8a73030a004411a80b315d9046e0a28d19028a000c4618149134a042c0bd407f880601fc572410581d6256c06a809881d303a41e04003800610141fe84e281d318145f68124814f295c0968ae680770164574800300762b9407588c314e601fe2038005142d00ee2018003800601645748aeb08e629ca001caeb00062b9401d895b14e60214033805915d201cc0c3807f00b22ba41cb807301c6230c0788ad9045e2b54053860517da127c06d8ae681c7062402c8ae9072e01cc06a80c301c6181430e83c106c60d9c1b78ae715c6070c68840e380e201cc02c8ae917da2fec090814503fa05344d28107024a02e60bd8ae280ff2bb4539806700e60164574807f035a181430080b90c3612bc09c40b980e62fb40d5407f94e6021402c8ae900e6061a01dc00315ca2bac03f8ae701d6230c02c8ae915d602e401d8ae28173077430185f3036500ee57380ed01d6016457480b90926230c08d803b155102e6181805915d20e5c0398d52816b127c576407f80b22ba41cb807301aa0f1c539806700b22ba41cb80730c0a18045f680b9020a0502001caeb000601fc57380b512b602e607680b8816b2bac001807f15ce02d446180f101732b6411a822f15da127c56a40b580fe2b9c05a805915d20e5c03980d50172153c2ac861b0c12071205cc07100e6038a03fc05915d20e5c039807f0c0a180c5fd85f301722b6407680f112b6230c071c23d024102e611a8aed00b22ba45f281b315c501fe039805915d203541e0836712b603b40748ad8800701645748aeb072e01fc4ad80eb014e230c539805915d201cc06a823d00c218143008bfb0282000c03c40a780e6016457480d5078d01fe02c8ae915d60e5c03980d5010a102c50b8063032618ac05c860108360f041b18367090e2b9a039c07f00b22ba406180e317ca2b8c11183af01e203ac57380a715b2256c53980730ab6176c0d940e380fe030c576821f01c62bac02c8ae9073203541a288c301e203ac56c895b14e60dbc03984730ae5038e201807f80b22ba406a817d15ca03c40758067072a0cfc56c895b14e62b8c042807f0ab62fcc0598aed046a15a40a0822a816703c456c806700b22ba41ca8a7301d6256c042807f0ab6038c57085650c12176c6018bf301aa04fc0f88aeb03822b9c10b841b16e602ca0e0c0f115b229cc075895b010a035424f8ad5045e07042b48aa9030a30040aa8a1683e303c456c80eb12b601645748a7300fe156c601813f0aca18241ca80d508e60f120e0cc0303f104fe02c8ae906ce2b9c24f8ad5092607e4554407f80a201cc1b1836715ce0c2c03f832f07f22692039c073046e2aa44d28159180101fe03f8493155103e65f28ae480b301642618aec817705ec680405981e6230c077895b006e035409f805915d602ec68080f900f2056e20381fc81f302ec57283a300b22bac07a8ad9046a03cc461806101de256c0428a7301aa153c11d862b0306295a05dc05900cb100c5754059827e03d456c8235095a03cc461806101de256c01b808514e603541d28189038215a43158bed17f62fcc2c981f11a0209040ad8059134a3094032405994e60624077895b010a03cc46183a501aa03d456c8235027e2b8c03081c117f612b45f681f11a02090411c80bb00b2102c50b83ff08120e0c5bb80f9006a0c3c5738c8704022e9a120c0f3047b102c0fe41f1918604840fe840b03e22b9211dc55117e6153c09f8ae301ea2b6411a80f311860184077895b006e021453980d5047618ac0c28a1701320da4573842702d508ee1d1839f15ca0ebc5734239810a230c030856917e62b645e08aa8827f29cc09f8189045706145758227880e285a09fc22715ca0e8c07a8ad9046a03cc461806101de256c01b808514e6035405f81c117f608ac0ad8225028a07f410e89a5027e05ea115c0f301ea08a6249811a844f030c5f1422391862ba40be8345043f2f8c571421d94e6230c0fe814d17a6269210ac12700d501be037829c841b144400b4113884e044a0f3c30106d2079c2b580988413033c02283cc83e3317c19c8b3909322b8a057c0c3015e0d820f5c2b90a5a2d8a07bc0f7089506fe0df81a283c3019c045839b17dd06d60da83d703ca005a0eec39306ca18fa0b9cbd90bbe0e840b9831683b700f403c805501be29e20ebc0c118c107564b68847068225aa0e5c06100ce23b20c5c63d02960d04519413195ca0e84575409b999e026a091c529096a02f429183fd0261040e091810313d1048e0c5818f146d00b62948ce4803300b400c40af8a6202ba051c1230145061e0738186839315bc0d641c7857634c20ddc4e3004f009c25041a3892a005c08ac529096a1284185811482330af4628407b8a5e046201dc03b00f5017e27c802300bd064645281911511026e04d84a283230d0454541038326297a00cc103032200620cac6e30dd2115c372419186b201aa0bec8c315ca0d0c57441799552256c1048ad482c72c44587834111b505760a788c28093012400b4139872e04e209bc0e7026d001606f800481470fcc051415b80c22f520a8c1010329038e07280e2828306240e541398312) (q (ReplayFast.packedGroup 6 0xc0008aeb026206242b4845f045a285c0cb808280532b941d38001007600ac46180cb079a2bac01e895b009600a2015c0df005615542cc83a700020f340018471090606a40c48aea8057037c00289a5007201c4001822500f200ac680403b95ca00144d2800314ae03f40c1803b118600e406f80450b2e16545fd858d00f205940208d00808b2b9401d88c301be295c0c183a7000600040d48471079900ee52b83a7000a000406583cd15d6122401d895b0096031a021c005134a0d8c1be823712b5010620d8b6a807b11c453980850742019c00289a5000600040c480d9179206a41168597010616040cb845f142d00ee00289a5007e02141d0806708e2000c07e818f14e6036410581cf17921654100822d0b1a059420d81f703d2034c56a403781fe285a01ac36306ce0cbc02b895a801b015461481dc800b0014006895b0002014c014800d12b600140ba81d880530114054400d800a0034571802914ae042420a817a801f035c0018121001e15540c68aea805329cc04088c3006e035c0068ae3012a0014226847100060584105817f0b2e16542858bfb0b022fcc090809906c600a400280030906080c5758153142e040418b40299a0a100c0be401b95da08d456c400d801a0364539400d800a000400d8a170422010c2388003118606bc5748a73030a073c266800d15b1006e0028471000600040a9840715d601f44618a73031206a42cb8bfb00b2048200cc12101ae3192009c5df17b20cd400a8bf8801f039c0018037024215442aa8bf30b320264665820b06c6029a002c00f0832054c50b8159118629cc0028ae3002600646808ae90812100c26184c90a46005a009c03d01be000c00080790a9e15442ac85df17b217743048133002a0c7c1b1801315d20ea414b8ae50262317a009c07f035a2baa002c01315ca000404088c30052006c0a98a73142e001457483cd02ae005a00dc00f0036183a014c01315ca230c0148ae91186000c1c2895b06f22b9c1cd830306c600ac11080ab0a9d00ae26682288053004c5728003068629cc03f800515d6285c23981530dc9006e0838a170212295c0018bbf0afe2fcc0078b8106c6004c572841902b229cc46180df000a2ba41c28c7912b5004e02d8309002600ac0148d168027004c086810b06fe005a009c00f00b60c2401a812b001e016c184832f0666004c52b80030002100c10881530206230c50b8a7302a2006c0db81a4803715542b080df00c2114c043836300060004554811f01c22f944ad8ad915da0e1465681d1026a08b461b4013801e016c184832f08a605bc094400f801e2ba400d84130025006e209800f15d20fe4571801907ce000c000804d118600f402a85510bba0c8200cc001068a0844461401387f22b8c08b800306d60dbc1b6895b1a36230c1a286e1056e1b9a007c0030002003c1fc801307520f3414b8aeb0b5e05a4680841302ae0652009c00f00020e9c1e6400f889e0d8c1f383f915c605a4461800314e6037c0078d0117ea130c2668aed15b208d42018aeb074a05bc2058a57009e285a007c0df007a000c03c854f0aa22f642ee801b063a2b9400a840b0266285a001c00314e500361008205041e2b540da8aa8801703740c080988007051400080031186002c50b8147009a2692005c003118605140058ae90002003c571840b180200345728d1b15522b644ad820f0025002e00188c3028a2ffa001c07100060b740fe400380e2056c5758189029a26940fe810701be01840a2800109c2137c01d895b010a00dc020829104ea2b840bd8ae300b2102c572813100e6000c52b808f02d6065c0af8019010601bc0058ae902f2004a001caeb0312037c0014073845a2fbc5f68c5e80070584001406f810a07fc24f820115da025c11f854480b3041c0bd807108163402020c03b12b601c40ad8aeb031205344d281fd020e037c0a28bd7021e102c57281310176000e05c8a5715c200dc0428aeb00c2079c62f800315cd00ee038815b15d606240a689a503fa041c06f8061007606740cb8a57081604c4572808715c2014c046817702ea01040de803505fa016419a8bed17de08cc11f8ad9098e2bb202cc00102fa34041bb8385041101061558ad48077014c046815b03fa041c0a2821d052209d4037840b15c205b409582fd15ca04c452b83f90146021c680833500072fb40448bef15aa08fc05a4001800200ec4ad400181662bac539818900b22ba4239839700e6035404280030782180c300860717e6166409b81a9013205140008041006e050455488c316fe2b64129809c80070164574836f15c6000c02c8ae901860d8c1b38d1115cd000e20d8a7300b22ba40598aeb072e000c06a80bf08e606240718ae101f2285c22c861d0c4616042cd80750352269404081fc81c702cc575818900b22ba423980eb12b6035407681a9026e0b9c56c80f1118607f420580e315c903b60598aeb00b22ba403981c881d7016457480b315d60e5c00180d5017e03b456c8a7308e6062407580f915c20b9c09b85930c36116207cc11103120a440a18459028a188c2cd81a881d7016457480b315d629cc23980eb118601cc06a80c3142e07f40f685970b262fec0b981db043e2b92040c159010102ce02c8ae901662b8c08d80f9118601542a785df024a041208dc15b01f303e4082c40315c9) (ReplayFast.packedGroup 6 0x5c0028333000e124c0018049002e02f40f2821303f600b42a1800105b1001e19981a28007005c29881c7183e000c0128091096a002c05740058012001425a80bd0a520794001812f196d001604880bd19ce01240028495000e0294016400599ce0012003c37903ae13540ff4005804a030466780bc8007005408a8001803213ec00180a1002a339c0008495017a00b4109800e8007005427d81e500460a44008400199ce005400c80bd002603bc07a80f301aa14a427d8281037207942c28023002212d40138199051a0a4c02f80010402001400681911a06058c11a825d0b6a2fec2d481df03c6001c001818b00ed0016140801b000a236c52c8a7f1622289458b81830932052c02e4005839607bc118888f027623b447a80870009006e0e581d51a06058c042823503de04ec00288ec80330ebc2ab852919ce055c19e80330042086424a81cd005e01b40164015824e13ec03481228027055c0178214801b004c0df87010e52154c13d85b90e5616cc006401380261c0439485050c8a193c2dd85cb0bb21ca438c8017066614a4379872709de154c07b80c9096a0af4687870e802708340f5872a802314a425a81ba801300240da80bc801f11f41f7836101a2030c067809a801b02f40fa811903c9002e0188546801332740d140058746126467a4003813e23d2000ca73000a2694001800f0312004457480e708e606a42cb85810002004c01b4001801e0044574847301ce002c4ad800d15c6000400a836300ae02a422a800915ce00144d28309006a0f9c22885af03a605ac50b80c50072057200ac011001e2ba423980e700122b9c1ce818900060f142b781a880270044005895b15ca004c058817c80270024573830317da004409e8ae8801b0044005895b001e2ba4239800915ce000c006815c80230044571800f00122b9c00289a5002a256c1b482370abe2fcc2c0801f00262b9200ac0190022003c0c4800915ce00144d2801b15ca00540f080290b020074680401b80320024573800f073a0624045840b0026285c2c18063003630da014c019001e06240048ae7002a059c0f0401f80320024573800f073a06240458067002a15a200ec0b10075006e06f815c80331334261801a8023003c0c48005134a000c0088a1700ea16042c185970aaa007405681a716ba230c00c8224803b003c0088a17000a269407d800915ce0e740c4808b00062f0c1c180df15b23204461401196ba007452b8011083605aa008c40b15ca2d7400e8a5700220024573830316ba230c06f8061001e0e740c4808b0ad217cc1a84011832e023c000822d00d60eb457682350021007646180df000a2694030800915ce003c1ce81890116000c20e801d019a164461c8c370b26069c00cc2550023133456c400f95d6100c00780110016007c0be4011801e2bac0048ae708062b941cd8067011600144d280010756120c1e683630032340400884cd09862b6457680e5046a15a45f98237003f053c4ad401995d60eac2418001079a0d8c0048ae708062b94181839b000a26941c2895b016e08da007c00f15d5005606c80df02ba256a008c185044d003e2018ae500122b9c00289a5080e036c01f8a168013002400880648013003c4ad8a73000a2694005800915c6011c001802906c600ac4618d01003100465398189001e256c00289a500160e9c06c80030002102c0098a170afe07cc5f9847100860f32007c01506fa2ba4539801115d611cc1cb80e706c6003c61e4011820a29cc0088a570306021c01e801f002a0df4574836300122b8c0498001008208b403581a115c208fc05a821a80830cfc1ca80670acd004601e801f002a0df4574800915c60cfc1ca8a7301ce024c0018001033601ac1168407142e0614008403d802a0df4574800915c60cfc1ca8a7301ce0d8c575847301d1007e00a837d15d229cc07380030762007a00ac01515d229cc0048ae3000a269401e8403080e2b9450b8395067e317c01fcb7900e900f6539801515d2039c001801f95d6062423981a9001e164a00aca73000200a400f8487075205c403d400f80122b8c2ef8bd9024a00545724009801e00244ad40158806004c575400b95d2037400289a5007e005401e8ae500162b8c68c800914e605545738a1706ce01d4644809880170e54005403d81ba00144d2803f0006100c2058aeb142e004c07d857f17e62edc0d88099023a2b8c1b183e700a230b2005c36f067e002a00acae9000a269401f8003118606bc571801500320d9c0048ae6802b2ba446180dd02fa0ebc2018ae715d6332c2af8581002700144d28003081600da007c0010702338415d8cad07ea04a2004c3af00122ba41bc802914e5002600488c30026104c68c400981ba00f45728395000a269401f830b000601e42a785590bbe182419a80150012285c2038aeb14e611cc0074009800600242c18395177e0c5c52b8aeb185e044a009ccad12b600f41858ae5072a00040288bcf065e0d8c00289a5000605545398a17046e0614009855a807b0c2c1dc8005134a05f402882071a32104c197895b14e605541b18237033e285a015c005134a0df4021895b0abe2fcc04280d90b0200f452b802b081600ea01ec003177e285c0aa8bfe805700144d2802b080e00ee03a8a1680572b940338005134a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21547 : (runProg 6 (evenMask 217) (s21547,get4 s21547 0) p21547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R Z7195 u80 80),Z1076,Z1076⟩,(R u108 (R u107 Z2219 107) 108),Z3689⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z6757,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1341,(R Z7436 u80 80),Z1341,Z1341⟩,Z2482,(R Z3986 u90 90)⟩,⟨⟨(R u1 Z398 1),Z6856,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),Z7624,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z7040,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,Z1957,Z3425,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5837 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z7230,Z1114,Z1114⟩,(R Z2320 u61 61),Z3756⟩,⟨⟨(R u78 Z288 78),(R Z6781 u80 80),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1426,(R Z7469 u80 80),Z1426,Z1426⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4162 u84 84)⟩,⟨⟨(R u78 Z467 78),Z6890,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1738 u50 50),Z7711,(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z3257,(R Z5120 u84 84)⟩,⟨⟨(R u71 Z751 71),Z7090,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1995 7),Z3491,(R Z5381 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),Z7267,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2377 126),Z3854⟩,⟨⟨(R u71 Z321 71),Z6807,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1555 29),(R Z7524 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 (R u116 Z2909 116) 120),(R Z4482 u100 100)⟩,⟨⟨(R u107 Z538 107),Z6916,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1822,(R Z7753 u28 28),Z1822,Z1822⟩,Z3323,(R (R Z5192 u84 84) u124 124)⟩,⟨⟨Z866,(R Z7129 u28 28),Z866,Z866⟩,Z2052,Z3570,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6738 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1212 120),Z7367,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u107 Z2433 107),Z3879⟩,⟨⟨(R u7 Z340 7),Z6832,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1604,(R Z7588 u28 28),Z1604,Z1604⟩,(R u121 Z2963 121),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨Z599,Z6966,Z599,Z599⟩,Z1919,Z3376,Z5246⟩,⟨⟨Z940,Z7158,Z940,Z940⟩,(R u121 (R u107 Z2121 107) 121),Z3644,Z5616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5736 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z7204,Z1082,Z1082⟩,(R u108 (R u107 Z2223 107) 108),Z3696⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z7445 u28 28) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u108 Z2491 108),Z4018⟩,⟨⟨(R u65 Z418 65),Z6862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z7644 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3202 126),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u7 Z714 7),Z7046,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1968,Z3434,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5957,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u118 118),Z7241,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2339,Z3762⟩,⟨⟨Z296,(R Z6785 u80 80),Z296,Z296⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z7491 u28 28),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,(R u62 Z2792 62),(R Z4206 u100 100)⟩,⟨⟨(R u78 Z484 78),Z6895,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1756,(R Z7734 u28 28),Z1756,Z1756⟩,(R u126 (R u120 Z3292 120) 126),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R Z780 u14 14),Z7100,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u71 Z2010 71),Z3501,(R Z5402 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6723,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z7275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2386 126),Z3861⟩,⟨⟨(R u71 Z328 71),Z6811,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1571,Z7539,Z1571,Z1571⟩,(R u120 (R u116 Z2921 116) 120),(R Z4510 u100 100)⟩,⟨⟨Z548,(R (R Z6936 u28 28) u80 80),Z548,Z548⟩,⟨(R (R Z1844 u44 44) u52 52),Z7769,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3333,(R Z5198 u90 90)⟩,⟨⟨(R u114 Z897 114),(R Z7134 u28 28),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u120 Z2070 120),Z3589,(R (R Z5501 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z7401 u28 28) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u107 Z2440 107),Z3883⟩,⟨⟨(R u7 Z344 7),(R Z6839 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7592 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4848 u100 100)⟩,⟨⟨(R u78 Z632 78),(R Z6992 u28 28),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1931,Z3384,Z5267⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z7178 u28 28),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R Z2157 u44 44),Z3651,(R Z5636 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5766 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1089,Z7210,Z1089,Z1089⟩,(R u108 (R u107 Z2269 107) 108),Z3713⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6771,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1379,(R (R Z7452 u28 28) u80 80),Z1379,Z1379⟩,(R u57 Z2522 57),Z4046⟩,⟨⟨(R u65 Z427 65),Z6868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z7690 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3211,(R Z5094 u84 84)⟩,⟨⟨(R u7 Z722 7),Z7065,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1977,Z3446,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6149,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z7249 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2346 u125 125),Z3818⟩,⟨⟨(R u7 Z309 7),(R Z6790 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z7502 u28 28),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R Z2848 u53 53) u56 56),(R Z4247 u124 124)⟩,⟨⟨Z514,Z6904,Z514,Z514⟩,⟨Z1768,(R Z7741 u28 28),Z1768,Z1768⟩,(R u126 (R u120 Z3305 120) 126),(R Z5150 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7108 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),Z3524,Z5433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6728,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z7300 u80 80),Z1182,Z1182⟩,(R u126 (R u78 Z2393 78) 126),Z3866⟩,⟨⟨(R u71 Z332 71),Z6817,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1588,Z7549,Z1588,Z1588⟩,(R u57 Z2937 57),(R Z4666 u124 124)⟩,⟨⟨Z574,(R Z6941 u80 80),Z574,Z574⟩,⟨(R Z1897 u53 53),Z7802,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3352,(R Z5220 u124 124)⟩,⟨⟨Z922,Z7146,Z922,Z922⟩,(R u57 Z2089 57),Z3613,(R Z5597 u100 100)⟩⟩,⟨⟨⟨Z141,Z6748,Z141,Z141⟩,⟨(R u57 Z1244 57),(R Z7412 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2454,Z3915⟩,⟨⟨(R u71 Z366 71),(R Z6843 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1634,Z7598,Z1634,Z1634⟩,(R u57 Z3022 57),(R Z5060 u84 84)⟩,⟨⟨(R u78 Z686 78),(R Z6996 u28 28),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1943,Z3390,(R Z5290 u124 124)⟩,⟨⟨Z982,Z7183,Z982,Z982⟩,(R u108 Z2164 108),Z3661,(R Z5652 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5788 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z7219,Z1107,Z1107⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3737⟩,⟨⟨(R Z269 u14 14),Z6776,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1390,(R Z7463 u80 80),Z1390,Z1390⟩,Z2632,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z456,Z6882,Z456,Z456⟩,⟨Z1714,Z7705,Z1714,Z1714⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z7077 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),Z3472,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6714,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z7258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2356 62),Z3830⟩,⟨⟨(R u7 Z317 7),(R Z6796 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z7514,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u120 (R u117 Z2855 117) 120),(R Z4350 u115 115)⟩,⟨⟨(R u107 Z523 107),Z6910,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1790 u43 43),(R Z7747 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3319,(R Z5171 u84 84)⟩,⟨⟨(R u65 Z849 65),Z7120,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,Z3563,(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6733 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R Z7343 u28 28),Z1196,Z1196⟩,(R Z2423 u43 43),Z3875⟩,⟨⟨(R u7 Z336 7),Z6824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1600 u93 93),(R Z7578 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2947 57),(R Z4768 u90 90)⟩,⟨⟨(R u108 Z587 108),Z6954,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1908,Z3359,Z5237⟩,⟨⟨Z930,Z7152,Z930,Z930⟩,(R u121 (R u107 Z2112 107) 121),Z3619,(R Z5606 u124 124)⟩⟩,⟨⟨⟨Z163,Z6752,Z163,Z163⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7418 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2477 u44 44) u64 64),Z3943⟩,⟨⟨Z387,Z6849,Z387,Z387⟩,⟨(R Z1656 u80 80),Z7609,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z7011,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,Z1951,Z3417,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R Z1046 u53 53),(R Z7191 u80 80),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u108 Z2177 108),Z3670,(R (R Z5691 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R Z7197 u80 80),Z1077,Z1077⟩,(R u108 (R u107 Z2220 107) 108),Z3690⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z6758,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1355,(R Z7437 u80 80),Z1355,Z1355⟩,(R u108 Z2485 108),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z401 1),Z6857,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1672 1),(R Z7633 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),Z7042,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1961,Z3427,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5845 u115 115) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z7231,Z1116,Z1116⟩,Z2330,Z3757⟩,⟨⟨(R u78 Z290 78),(R Z6782 u80 80),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7471 u80 80),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u78 Z473 78),(R Z6891 u28 28),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u114 Z1744 114),Z7712,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z3258 u125 125),(R (R Z5125 u84 84) u124 124)⟩,⟨⟨(R Z754 u80 80),Z7092,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1996 7),Z3495,(R (R Z5395 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),Z7269,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2380 126),Z3858⟩,⟨⟨(R u71 Z322 71),(R Z6808 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1557 29),(R Z7526 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4486 u100 100)⟩,⟨⟨Z540,(R Z6932 u80 80),Z540,Z540⟩,⟨Z1825,(R Z7756 u28 28),Z1825,Z1825⟩,Z3324,(R Z5195 u90 90)⟩,⟨⟨Z875,(R Z7130 u28 28),Z875,Z875⟩,(R Z2053 u56 56),Z3572,Z5487⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),Z7378,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u107 Z2434 107),Z3880⟩,⟨⟨(R u7 Z341 7),Z6834,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1605 u93 93),(R Z7589 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4841 u100 100)⟩,⟨⟨(R u29 Z618 29),Z6983,(R u29 Z618 29),(R u29 Z618 29)⟩,Z1924,Z3378,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z942,Z7160,Z942,Z942⟩,(R u121 (R u107 Z2123 107) 121),Z3645,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1083,(R Z7205 u28 28),Z1083,Z1083⟩,(R u108 (R u107 Z2224 107) 108),Z3707⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6764 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z7446 u28 28) u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2497 108),Z4022⟩,⟨⟨(R u65 Z421 65),Z6863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z7668,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3203 126),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7048,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1974 u118 118),Z3441,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5989 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u118 118),Z7243,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2342 u125 125),Z3763⟩,⟨⟨(R u7 Z304 7),(R Z6786 u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1461 29),Z7493,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R (R (R Z2795 u50 50) u53 53) u56 56),Z4226⟩,⟨⟨(R Z490 u90 90),Z6896,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u114 Z1757 114),(R Z7736 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z3293 126),(R (R Z5137 u84 84) u100 100)⟩,⟨⟨(R Z782 u14 14),Z7102,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u71 Z2012 71),Z3505,(R (R (R Z5410 u90 90) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z7278,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2388 126),Z3862⟩,⟨⟨(R u71 Z329 71),Z6812,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1572,Z7541,Z1572,Z1572⟩,(R u120 (R u116 Z2922 116) 120),(R Z4570 u115 115)⟩,⟨⟨Z551,(R Z6938 u80 80),Z551,Z551⟩,⟨Z1871,Z7777,Z1871,Z1871⟩,Z3339,(R Z5201 u90 90)⟩,⟨⟨(R u114 Z909 114),(R Z7136 u28 28),(R u114 Z909 114),(R u114 Z909 114)⟩,(R u120 Z2072 120),Z3591,(R Z5502 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6743,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z7403 u80 80),Z1235,Z1235⟩,(R u107 Z2444 107),Z3886⟩,⟨⟨(R u71 Z361 71),(R Z6840 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7594 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3018,(R Z4903 u124 124)⟩,⟨⟨(R Z651 u93 93),(R Z6993 u28 28),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1935,Z3385,Z5270⟩,⟨⟨Z971,Z7179,Z971,Z971⟩,(R Z2159 u44 44),Z3654,Z5637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z7212,Z1103,Z1103⟩,(R u108 (R u107 Z2272 107) 108),Z3715⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6772,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1386,(R Z7453 u80 80),Z1386,Z1386⟩,(R u116 (R u114 Z2602 114) 116),(R Z4122 u84 84)⟩,⟨⟨(R u65 Z430 65),Z6869,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1706 u113 113),(R Z7692 u28 28),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z3231,(R Z5095 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z7072 u28 28) u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1981 7),Z3469,(R Z5351 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R Z7250 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2348,Z3821⟩,⟨⟨(R u7 Z310 7),(R Z6792 u80 80),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z7505,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2850 u56 56),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R Z515 u43 43),Z6906,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1771,(R Z7742 u28 28),Z1771,Z1771⟩,(R u126 Z3306 126),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u1 Z823 1),Z7110,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),Z3546,Z5435⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,(R Z7310 u28 28),Z1184,Z1184⟩,(R u126 (R u78 Z2394 78) 126),Z3868⟩,⟨⟨(R u71 Z333 71),Z6818,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1589,Z7558,Z1589,Z1589⟩,(R u57 Z2940 57),Z4670⟩,⟨⟨(R u108 Z576 108),Z6948,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u117 Z1900 117),Z7803,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3353,Z5221⟩,⟨⟨Z924,Z7147,Z924,Z924⟩,(R u57 Z2091 57),Z3614,Z5598⟩⟩,⟨⟨⟨Z156,(R Z6749 u80 80),Z156,Z156⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z7413 u28 28) u80 80),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2463,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z367 71),(R Z6845 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1637,Z7605,Z1637,Z1637⟩,(R u57 Z3029 57),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R u78 Z687 78),(R Z6998 u28 28),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1945,Z3412,Z5291⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z7185,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u108 Z2166 108),Z3663,(R Z5671 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5821 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z7220,Z1108,Z1108⟩,Z2295,Z3750⟩,⟨⟨Z270,Z6778,Z270,Z270⟩,⟨Z1391,(R Z7465 u80 80),Z1391,Z1391⟩,Z2633,(R Z4146 u84 84)⟩,⟨⟨(R Z461 u14 14),Z6884,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1723,Z7706,Z1723,Z1723⟩,(R (R Z3235 u61 61) u64 64),(R Z5116 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7079 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1990 7),Z3475,(R Z5372 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z7260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2360 62),Z3833⟩,⟨⟨(R u71 Z318 71),Z6797,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z7515,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u120 Z2859 120),(R Z4422 u100 100)⟩,⟨⟨(R u107 Z526 107),Z6911,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1791 u43 43),(R Z7748 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3320,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u65 Z851 65),Z7121,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2035,Z3564,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6734,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z7355 u28 28),Z1203,Z1203⟩,(R Z2426 u43 43),Z3876⟩,⟨⟨(R u7 Z337 7),(R Z6829 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1601 u93 93),Z7580,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R (R u57 Z2948 57) u61 61),Z4771⟩,⟨⟨(R u108 Z588 108),(R Z6961 u28 28),(R u108 Z588 108),(R u108 Z588 108)⟩,(R u117 Z1909 117),Z3372,Z5239⟩,⟨⟨Z932,Z7153,Z932,Z932⟩,(R u121 Z2115 121),Z3620,Z5607⟩⟩,⟨⟨⟨Z164,Z6753,Z164,Z164⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7424 u28 28) u80 80),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2479 u44 44) u64 64),Z3947⟩,⟨⟨(R u1 Z389 1),Z6851,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1658 u80 80),Z7611,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z3057 121),(R Z5072 u84 84)⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z7017,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,Z1952,Z3418,(R Z5306 u115 115)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7192 u28 28) u80 80),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2187 u122 122),Z3672,(R (R Z5707 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5730 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z7199 u80 80),Z1079,Z1079⟩,(R u108 (R u107 Z2221 107) 108),Z3691⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z6759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R Z7439 u80 80),Z1358,Z1358⟩,(R u108 Z2486 108),Z4006⟩,⟨⟨(R u1 Z402 1),Z6858,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1674 1),Z7634,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z7043 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1963,Z3428,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5852 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R Z7238 u28 28),Z1119,Z1119⟩,Z2332,Z3759⟩,⟨⟨(R u78 Z291 78),(R (R Z6783 u28 28) u80 80),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z7473 u80 80),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u78 Z477 78),Z6893,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u114 Z1746 114),Z7713,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z3259 u125 125),(R Z5126 u84 84)⟩,⟨⟨Z777,(R Z7097 u28 28),Z777,Z777⟩,(R u7 Z1997 7),Z3498,(R Z5396 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6720,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),Z7271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2382 126),Z3859⟩,⟨⟨(R u71 Z326 71),Z6809,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,(R Z7528 u28 28),Z1560,Z1560⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨Z546,(R Z6933 u80 80),Z546,Z546⟩,⟨Z1831,(R Z7760 u28 28),Z1831,Z1831⟩,Z3326,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨Z878,(R Z7131 u28 28),Z878,Z878⟩,(R Z2054 u56 56),Z3574,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6740,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),(R Z7398 u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u107 Z2438 107),Z3881⟩,⟨⟨(R u7 Z342 7),Z6836,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,(R Z7590 u28 28),Z1606,Z1606⟩,(R u62 (R u57 Z2966 57) 62),(R Z4842 u100 100)⟩,⟨⟨(R Z621 u14 14),Z6984,(R Z621 u14 14),(R Z621 u14 14)⟩,Z1925,Z3380,(R Z5257 u100 100)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z7164,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u121 (R u107 Z2125 107) 121),Z3647,(R Z5630 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5752 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1086,Z7207,Z1086,Z1086⟩,(R u108 (R u107 Z2225 107) 108),Z3708⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6766,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R (R Z7448 u28 28) u80 80),Z1368,Z1368⟩,(R Z2504 u80 80),(R Z4030 u115 115)⟩,⟨⟨(R u65 Z422 65),Z6864,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z7688 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3209 126),(R Z5089 u84 84)⟩,⟨⟨(R u7 Z719 7),Z7050,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1975 u118 118),Z3443,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6009,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z7245,Z1129,Z1129⟩,(R Z2344 u125 125),Z3789⟩,⟨⟨(R u7 Z305 7),(R Z6787 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u29 Z1464 29),Z7494,(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2825,(R Z4245 u124 124)⟩,⟨⟨Z496,(R Z6902 u80 80),Z496,Z496⟩,⟨(R u114 Z1758 114),(R Z7738 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 Z3294 126),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z783,Z7104,Z783,Z783⟩,(R u71 Z2013 71),Z3512,(R (R Z5411 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),Z7284,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 (R u78 Z2390 78) 126),Z3863⟩,⟨⟨(R u71 Z330 71),Z6813,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1585,Z7546,Z1585,Z1585⟩,(R u120 (R u116 Z2923 116) 120),(R Z4630 u115 115)⟩,⟨⟨Z557,(R Z6939 u80 80),Z557,Z557⟩,⟨Z1893,Z7798,Z1893,Z1893⟩,Z3341,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7138,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2078 u100 100),Z3593,(R Z5508 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6745,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R Z7404 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2446 107),Z3895⟩,⟨⟨(R u71 Z363 71),(R Z6841 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7596 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3019 57),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u78 Z683 78),(R Z6994 u28 28),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1936,Z3386,(R Z5275 u124 124)⟩,⟨⟨Z973,Z7180,Z973,Z973⟩,(R Z2160 u44 44),Z3656,(R (R Z5645 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5772 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1104,Z7216,Z1104,Z1104⟩,(R u108 (R u107 Z2275 107) 108),Z3733⟩,⟨⟨Z247,Z6773,Z247,Z247⟩,⟨Z1388,(R Z7461 u80 80),Z1388,Z1388⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z436,Z6875,Z436,Z436⟩,⟨Z1712,(R Z7694 u28 28),Z1712,Z1712⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7074 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1984 7),Z3470,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z7252 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2351 62),Z3823⟩,⟨⟨(R u7 Z314 7),Z6793,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z7512 u28 28),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u120 (R u117 Z2853 117) 120),(R Z4286 u90 90)⟩,⟨⟨(R Z518 u43 43),(R Z6907 u28 28),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1787 u43 43),(R Z7743 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3317,(R Z5156 u84 84)⟩,⟨⟨(R u65 Z843 65),Z7111,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),Z3547,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6731,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,Z7313,Z1187,Z1187⟩,Z2401,Z3873⟩,⟨⟨Z334,(R Z6819 u28 28),Z334,Z334⟩,⟨Z1597,(R Z7568 u28 28),Z1597,Z1597⟩,(R u57 Z2941 57),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u108 Z581 108),Z6950,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u117 Z1903 117),Z7809,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3355,(R Z5235 u100 100)⟩,⟨⟨Z926,Z7149,Z926,Z926⟩,(R u57 Z2093 57),Z3615,Z5600⟩⟩,⟨⟨⟨Z161,Z6750,Z161,Z161⟩,⟨(R u121 Z1276 121),(R Z7415 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2469,Z3931⟩,⟨⟨(R u71 Z370 71),(R Z6847 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1643,Z7606,Z1643,Z1643⟩,(R u57 Z3031 57),(R Z5065 u84 84)⟩,⟨⟨(R u78 Z695 78),Z7002,(R u78 Z695 78),(R u78 Z695 78)⟩,Z1949,Z3413,(R Z5296 u124 124)⟩,⟨⟨Z1023,(R Z7188 u80 80),Z1023,Z1023⟩,(R u108 Z2173 108),Z3666,(R (R Z5685 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z7222,Z1110,Z1110⟩,Z2310,Z3753⟩,⟨⟨(R Z271 u14 14),(R Z6779 u80 80),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1392,(R Z7467 u80 80),Z1392,Z1392⟩,(R Z2635 u52 52),(R Z4150 u84 84)⟩,⟨⟨(R Z462 u14 14),(R Z6886 u80 80),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1734,Z7707,Z1734,Z1734⟩,Z3246,(R Z5117 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z7085 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1992 7),Z3488,(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6716 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z7262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2362 62),Z3837⟩,⟨⟨(R u71 Z319 71),Z6801,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,Z7517,Z1553,Z1553⟩,(R u120 Z2860 120),Z4426⟩,⟨⟨(R u107 Z529 107),Z6912,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7749 u28 28),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3321,(R Z5177 u84 84)⟩,⟨⟨(R u65 Z854 65),Z7123,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2041,Z3566,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u56 56),(R Z7357 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u107 Z2428 107),Z3877⟩,⟨⟨(R u7 Z338 7),Z6830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1602 u93 93),Z7581,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2956 121),(R Z4782 u124 124)⟩,⟨⟨(R u108 Z592 108),Z6963,(R u108 Z592 108),(R u108 Z592 108)⟩,(R u117 Z1911 117),Z3373,Z5240⟩,⟨⟨Z935,Z7155,Z935,Z935⟩,(R u121 Z2117 121),Z3633,Z5609⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6754 u28 28),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7427 u80 80),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2480 u44 44) u64 64),(R Z3955 u115 115)⟩,⟨⟨(R u1 Z392 1),Z6853,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z7613,Z1659,Z1659⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z7038 u80 80),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,Z1954,Z3422,(R Z5312 u124 124)⟩,⟨⟨(R u117 Z1056 117),(R Z7193 u80 80),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u108 (R u107 Z2216 107) 108),Z3675,Z5709⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5731,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1080,Z7202,Z1080,Z1080⟩,(R u108 (R u107 Z2222 107) 108),Z3692⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6761,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,(R (R Z7444 u28 28) u80 80),Z1361,Z1361⟩,Z2488,Z4010⟩,⟨⟨(R u65 Z415 65),Z6860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1675 1),(R Z7643 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),Z7045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1965,Z3430,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5868 u115 115) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u118 118),Z7240,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2336,Z3760⟩,⟨⟨(R u78 Z293 78),(R Z6784 u80 80),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z7474 u80 80),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4186 u84 84)⟩,⟨⟨(R u78 Z479 78),Z6894,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u114 Z1755 114),(R Z7733 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z3260 u125 125),(R (R (R Z5133 u84 84) u100 100) u115 115)⟩,⟨⟨(R Z779 u14 14),Z7099,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u71 Z2007 71),Z3500,(R (R Z5401 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6721 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z7273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 (R u78 Z2384 78) 126),Z3860⟩,⟨⟨(R u71 Z327 71),Z6810,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u29 Z1566 29),Z7532,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2913 120),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z547,(R Z6935 u80 80),Z547,Z547⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7762 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3327,(R Z5197 u90 90)⟩,⟨⟨(R Z887 u50 50),(R Z7132 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,(R Z2055 u56 56),Z3579,Z5493⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1228 120),(R Z7400 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u107 Z2439 107),Z3882⟩,⟨⟨(R u7 Z343 7),Z6838,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,(R Z7591 u28 28),Z1614,Z1614⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u78 Z629 78),Z6985,(R u78 Z629 78),(R u78 Z629 78)⟩,Z1928,Z3382,(R Z5266 u124 124)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z7166,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z2136,Z3649,Z5631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5761,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z7208,Z1088,Z1088⟩,(R u107 Z2241 107),Z3710⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6769 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1374,(R (R Z7450 u28 28) u80 80),Z1374,Z1374⟩,(R u57 Z2521 57),(R Z4042 u124 124)⟩,⟨⟨(R u65 Z424 65),Z6866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z7689 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u7 Z720 7),Z7063,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1976 u118 118),Z3445,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6057,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z7248 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2345 u125 125),Z3817⟩,⟨⟨(R u7 Z306 7),(R Z6788 u80 80),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z7496,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2843,(R Z4246 u124 124)⟩,⟨⟨Z499,Z6903,Z499,Z499⟩,⟨(R Z1760 u100 100),(R Z7740 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u120 Z3304 120) 126),(R Z5147 u84 84)⟩,⟨⟨(R u1 Z814 1),Z7106,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2016 71),Z3517,(R (R Z5417 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z7299 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2391 126),Z3864⟩,⟨⟨(R u71 Z331 71),Z6815,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1586,Z7547,Z1586,Z1586⟩,(R u120 (R Z2928 u118 118) 120),(R Z4654 u115 115)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z6940 u80 80),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1894 u53 53),Z7800,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3351,(R Z5207 u90 90)⟩,⟨⟨Z919,Z7145,Z919,Z919⟩,Z2083,Z3596,(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6747,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z7406 u80 80),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2451,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z364 71),(R Z6842 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1633,Z7597,Z1633,Z1633⟩,(R u57 Z3020 57),(R Z5058 u84 84)⟩,⟨⟨(R u78 Z684 78),(R Z6995 u28 28),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1937,Z3388,Z5276⟩,⟨⟨Z976,Z7181,Z976,Z976⟩,(R Z2162 u44 44),Z3658,(R Z5646 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5773,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z7217 u28 28),Z1105,Z1105⟩,(R u108 Z2281 108),Z3735⟩,⟨⟨(R Z268 u14 14),Z6774,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1389,(R Z7462 u80 80),Z1389,Z1389⟩,Z2629,(R Z4130 u84 84)⟩,⟨⟨Z440,Z6877,Z440,Z440⟩,⟨Z1713,(R Z7696 u28 28),Z1713,Z1713⟩,(R (R Z3233 u61 61) u64 64),(R Z5101 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7075 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),Z3471,(R (R Z5362 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z7254 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2354 62),Z3824⟩,⟨⟨(R u7 Z315 7),Z6795,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1541 126),Z7513,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 (R u117 Z2854 117) 120),(R Z4322 u100 100)⟩,⟨⟨(R Z519 u43 43),Z6909,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1788,(R Z7745 u28 28),Z1788,Z1788⟩,Z3318,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z7118 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),Z3550,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z7322 u28 28),Z1193,Z1193⟩,Z2404,Z3874⟩,⟨⟨(R u7 Z335 7),Z6822,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1598,Z7571,Z1598,Z1598⟩,(R u57 Z2945 57),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u108 Z582 108),Z6952,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u117 Z1905 117),Z7834,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3357,Z5236⟩,⟨⟨Z928,Z7151,Z928,Z928⟩,(R u57 Z2100 57),Z3616,Z5601⟩⟩,⟨⟨⟨Z162,Z6751,Z162,Z162⟩,⟨(R u121 Z1277 121),(R Z7416 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2475 u44 44) u64 64),Z3935⟩,⟨⟨(R Z386 u80 80),Z6848,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1650,Z7607,Z1650,Z1650⟩,(R u57 Z3033 57),(R Z5066 u84 84)⟩,⟨⟨(R u78 Z696 78),Z7009,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1950,Z3415,Z5297⟩,⟨⟨(R u29 Z1025 29),(R Z7189 u80 80),(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R u108 Z2175 108),Z3668,(R Z5686 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5830 u115 115) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z7224,Z1113,Z1113⟩,(R Z2316 u61 61),Z3754⟩,⟨⟨(R u78 Z287 78),(R Z6780 u80 80),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1393,(R Z7468 u80 80),Z1393,Z1393⟩,(R u117 Z2761 117),(R Z4158 u84 84)⟩,⟨⟨Z464,Z6888,Z464,Z464⟩,⟨(R Z1735 u50 50),Z7709,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z3247,(R Z5119 u84 84)⟩,⟨⟨(R u71 Z749 71),Z7088,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1993 7),Z3489,(R (R Z5380 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6717,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z7265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2365 62),Z3840⟩,⟨⟨(R u71 Z320 71),Z6803,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u29 Z1554 29),(R Z7522 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u117 Z2865 117),(R Z4474 u100 100)⟩,⟨⟨(R u107 Z535 107),Z6914,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1819,(R Z7751 u28 28),Z1819,Z1819⟩,Z3322,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩,⟨⟨Z864,(R Z7128 u28 28),Z864,Z864⟩,Z2048,Z3569,Z5472⟩⟩,⟨⟨⟨Z88,Z6737,Z88,Z88⟩,⟨(R Z1207 u56 56),(R Z7359 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2430,Z3878⟩,⟨⟨(R u7 Z339 7),Z6831,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1603 u93 93),Z7583,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u121 Z2957 121),Z4783⟩,⟨⟨(R Z593 u80 80),Z6964,(R Z593 u80 80),(R Z593 u80 80)⟩,(R u117 Z1914 117),Z3375,(R Z5245 u124 124)⟩,⟨⟨Z938,Z7157,Z938,Z938⟩,(R u121 Z2119 121),Z3642,(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6756,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7434 u28 28) u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u108 Z2481 108),(R Z3978 u84 84)⟩,⟨⟨(R u1 Z395 1),Z6855,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1663 1),Z7615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z7039,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,Z1955,Z3424,(R Z5314 u90 90)⟩,⟨⟨(R Z1070 u93 93),(R Z7194 u80 80),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u108 (R u107 Z2217 107) 108),Z3677,Z5710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21547 ok21547)
