import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s28471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117004867103031372) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 126450682888250) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960776315076) (lf 6493947543058389352456) (lf 120960776315076) (lf 120960776315076)) (node (lf 3522847) (lf 7969885243834116915238) (lf 3522847) (lf 3522847))) (node (node (lf 112710479126669) (lf 9150341751067296202780) (lf 112710479126669) (lf 112710479126669)) (node (lf 33539064422427) (lf 9150566950839874437184) (lf 33539064422427) (lf 33539064422427)) (node (lf 8265136760400524181660) (lf 6124994649384040972300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424597)) (node (node (lf 14563942551) (lf 864783491727310888) (lf 14563942551) (lf 14563942551)) (node (lf 56630151028807) (lf 9150548943038434689100) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549880550) (lf 909818389160312852) (lf 136355549880550) (lf 136355549880550)) (lf 3506557)) (node (node (lf 14966841503) (lf 864785690750566444) (lf 14966841503) (lf 14966841503)) (node (lf 8117504253868195217548) (lf 909801899371872264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 7969714100451206758426) (lf 991349) (lf 991349)) (lf 112159246352442))) (node (node (node (lf 1089541) (lf 1008923973604081750) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 981902372551442490) (lf 3154468903) (lf 3154468903)) (node (lf 999917878962077846) (lf 8191102041038283653128) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3309867) (lf 7969903260431649685546) (lf 3309867) (lf 3309867))) (node (node (lf 1433745) (lf 85768618328092) (lf 1433745) (lf 1433745)) (node (lf 11732417495893935505438) (lf 981896874993221704) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 7010483400919983849484) (lf 14967070927) (lf 14967070927)) (lf 3375457)) (node (node (lf 85232590831888008332066826) (lf 8043645199630836695080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 127557845057556) (lf 16175177963) (lf 16175177963)) (lf 1008892087498440732)) (node (node (lf 123705863938193) (lf 8486367059599694495788) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893198023) (lf 936836691678330912) (lf 13893198023) (lf 13893198023)) (node (lf 1007677) (lf 7969849208440028119066) (lf 1007677) (lf 1007677)) (lf 963875882433953856))) (node (node (node (lf 581639) (lf 123154362826848) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 1117021358502264890) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930391) (lf 7674728314962298044424) (lf 136904298930391) (lf 136904298930391)) (node (lf 3506491) (lf 7305793463174249873470) (lf 3506491) (lf 3506491))) (node (node (lf 5435957261) (lf 1035913683047874588) (lf 5435957261) (lf 5435957261)) (node (lf 12953452704) (lf 1008923970718318664) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 7674728317161321299980) (lf 123710025113761) (lf 123710025113761)) (lf 3359083)) (node (node (lf 10478020867438799962132) (lf 1116985074618269736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113813212455107) (lf 9150566962934502342742) (lf 113813212455107) (lf 113813212455107)) (node (lf 1925351) (lf 1044926383081701398) (lf 1925351) (lf 1925351)) (lf 963862688294420520)) (node (node (lf 126455515504774) (lf 9150503889449974857772) (lf 126455515504774) (lf 126455515504774)) (node (lf 62128917192721) (lf 972891876976427088) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211529) (lf 7453340377673756033056) (lf 3211529) (lf 3211529)) (lf 112155286896647))) (node (node (node (lf 352267) (lf 1053968765702455398) (lf 352267) (lf 352267)) (node (lf 7084346957107568115856) (lf 7896161332227578953792) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610245001371) (lf 675616911396077580) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 1044949475913236548) (lf 3342663) (lf 3342663))) (node (node (lf 14027202705) (lf 9150566931048665137180) (lf 14027202705) (lf 14027202705)) (node (lf 55531042086981) (lf 1117015860944044104) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345245797105732) (lf 855766396733407252) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3506547)) (node (node (lf 2080595991) (lf 8265123222106065813544) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145137) (lf 7453376400973216923670) (lf 16175145137) (lf 16175145137)) (lf 94567060275244)) (node (node (lf 1400875) (lf 105557948629050) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 882780298318872584) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 7231916401692590342182) (lf 3195157) (lf 3195157)) (lf 128651921014856)))) (node (node (node (node (lf 155659) (lf 981901276328181844) (lf 155659) (lf 155659)) (node (lf 1351112876781576204) (lf 954875276826345530) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 48934106488855) (lf 7674539163777948139528) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 1044946175365038118) (lf 3277089) (lf 3277089))) (node (node (lf 6346382602072256233604) (lf 7527046286976412385308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94905178124558541550600218) (lf 8855446067257749012544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001999) (lf 7453160222693544607756) (lf 53332690001999) (lf 53332690001999)) (lf 3408215)) (node (node (lf 118757994446984) (lf 963862685005856808) (lf 118757994446984) (lf 118757994446984)) (node (lf 98531217785703672605851654) (lf 1035940071327170636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465768) (lf 909831583300042772) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 9060286475)) (node (node (lf 53330676293661) (lf 981879282807029804) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854109071898083468) (lf 909804098395127820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 7453232287984164061210) (lf 8121147479) (lf 8121147479)) (lf 119856096297018))) (node (node (node (lf 1409392645) (lf 1080981567373705302) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 1008926169741606970) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 7674611221371986198536) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 7453340386469849055280) (lf 3178801) (lf 3178801))) (node (node (lf 1695883) (lf 1116978477548388380) (lf 1695883) (lf 1695883)) (node (lf 1581121) (lf 1053954470104891464) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 7674566187574735667212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490145)) (node (node (lf 981871590655615114) (lf 8633941009990616088616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535120453641) (lf 8855446078252865290324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 6493947550754970746902) (lf 16175177901) (lf 16175177901)) (lf 1053928084040663068)) (node (node (lf 123708011454609) (lf 954857684640268332) (lf 123708011454609) (lf 123708011454609)) (node (lf 1695943) (lf 891806192560029738) (lf 1695943) (lf 1695943)) (node (lf 1827007) (lf 7969885237237047148570) (lf 1827007) (lf 1827007)) (lf 105562176782400))) (node (node (node (lf 1630343) (lf 1053965467436007520) (lf 1630343) (lf 1630343)) (node (lf 91882494649641645491191824) (lf 963875879145504832) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 7453376393276635529224) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 7896125283639350624284) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1080981565829988424) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 7674737324360576057356) (lf 123709622460577) (lf 123709622460577)) (lf 3506539)) (node (node (lf 121506572230797) (lf 8855355982071061905448) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314784459) (lf 9150593984532266614870) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925295) (lf 7453277321781414592534) (lf 1925295) (lf 1925295)) (lf 92368037249064)) (node (node (lf 2751782921) (lf 9150539918246993887276) (lf 2751782921) (lf 2751782921)) (node (lf 123709085573325) (lf 630578715964833800) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326217) (lf 1044942876427452448) (lf 3326217) (lf 3326217)) (lf 116557561364552))) (node (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 8855301943827497287824) (lf 8486457142587358347328) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 120960977551514) (lf 765688905285664780) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195211) (lf 1044949476047454278) (lf 3195211) (lf 3195211))) (node (node (lf 1812127763) (lf 1116978477548732444) (lf 1812127763) (lf 1812127763)) (node (lf 97926681079912863791333380) (lf 136347495727176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1612353544697692230) (lf 855768595756695572) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3408249)) (node (node (lf 6375596055) (lf 9150566937645734903848) (lf 6375596055) (lf 6375596055)) (node (lf 1495237412451287052) (lf 1117015860944076896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506789224625) (lf 7969903249436533407766) (lf 132506789224625) (lf 132506789224625)) (lf 963864887586111532)) (node (node (lf 58827831894059) (lf 981890277923356730) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 127552475791368) (lf 6107586627) (lf 6107586627)) (node (lf 3277079) (lf 8191147093527231856678) (lf 3277079) (lf 3277079)) (lf 131950724382792)))) (node (node (node (node (lf 548899) (lf 116557561495636) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 1080976068271767610) (lf 15906250925) (lf 15906250925)) (node (lf 103367511432038939215151126) (lf 7305631303900850290696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943))) (node (node (lf 7527046286980775231620) (lf 8633850931400998748188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094124061) (lf 1080969471202197568) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195727) (lf 7010456379322219577356) (lf 123710025195727) (lf 123710025195727)) (lf 3440987)) (node (node (lf 1269787) (lf 1035920280117526568) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 9150621000632472748108) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630370142498865226) (lf 127556502716436) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 85771235573788)) (node (node (lf 10805829789) (lf 1053936877918699564) (lf 10805829789) (lf 10805829789)) (node (lf 6376005711) (lf 104461456883732) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 1044926383350136858) (lf 974935) (lf 974935)) (lf 128652189450298))) (node (node (node (lf 1122437) (lf 119855827943514) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 1080983764853276730) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 7674638242969750470664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424567) (lf 7453376415266868084784) (lf 3424567) (lf 3424567))) (node (node (lf 1433759) (lf 864776897073512476) (lf 1433759) (lf 1433759)) (node (lf 35738221944865) (lf 981901273039798344) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332689952801) (lf 8191102043237306908684) (lf 53332689952801) (lf 53332689952801)) (lf 3424613)) (node (node (lf 18143888236565) (lf 954855485617012776) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 1080980466318475348) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974507) (lf 7969687076654419230742) (lf 1974507) (lf 1974507)) (lf 1116978478823964700)) (node (node (lf 1384581) (lf 94564711465004) (lf 1384581) (lf 1384581)) (node (lf 53331750412365) (lf 882802292242808880) (lf 53331750412365) (lf 53331750412365)) (node (lf 3195139) (lf 8191264180520473935898) (lf 3195139) (lf 3195139)) (lf 1053947874981527616))) (node (node (node (lf 9740205152082650513412) (lf 128651921014884) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607919) (lf 1035933474257174592) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 1044953873557159998) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 8486421093999130017820) (lf 10805715085) (lf 10805715085)) (node (lf 13624729795) (lf 1035947767908483144) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 8191291194421656813580) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3441009)) (node (node (lf 990879889489084556) (lf 954855486690852904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8043708269824413548682) (lf 9150621006130030886998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 7305766419586253045782) (lf 1974385) (lf 1974385)) (lf 1053934681110429736)) (node (node (lf 15637749927) (lf 9150548925446248644652) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579089) (lf 6124949611188743929864) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260685) (lf 7674755349754201849888) (lf 3260685) (lf 3260685)) (lf 119856096297032))) (node (node (node (lf 42334217707533) (lf 1117024658312331376) (lf 42334217707533) (lf 42334217707533)) (node (lf 319511) (lf 8043744292016778559552) (lf 319511) (lf 319511)) (node (lf 14832853197) (lf 891789696731086860) (lf 14832853197) (lf 14832853197)) (node (lf 3457357) (lf 1044949476315889738) (lf 3457357) (lf 3457357))) (node (node (lf 1243008891726479364) (lf 774711498777133096) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 954875284410613892) (lf 1080992560946430024) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257831) (lf 936833390257324052) (lf 15638257831) (lf 15638257831)) (lf 3506553)) (node (node (lf 10805829783) (lf 9150593959243499175976) (lf 10805829783) (lf 10805829783)) (node (lf 121510062301381) (lf 1117019159478976612) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 1044953870872805398) (lf 958547) (lf 958547)) (lf 94567328940076)) (node (node (lf 90068884532267569981440010) (lf 1053947873035026490) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623812) (lf 7231799291609604079624) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244315) (lf 7453340380972290916390) (lf 3244315) (lf 3244315)) (lf 954875280517398604)))) (node (node (node (node (lf 1597573) (lf 1117009264881107028) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1008922871206674490) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 7231871349203642138632) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 7969876238833885413418) (lf 3162411) (lf 3162411))) (node (node (lf 81605370723245044590002182) (lf 85766739279900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 9150639008433912496192) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 7674539165976971395084) (lf 123710025162911) (lf 123710025162911)) (lf 3162463)) (node (node (lf 32437673615379) (lf 864783492264230952) (lf 32437673615379) (lf 32437673615379)) (node (lf 1035941177349128326) (lf 963886875201421396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 936859778536783892) (lf 15906726091) (lf 15906726091)) (lf 918820095219302428)) (node (node (lf 10805813393) (lf 7527136367765052981292) (lf 10805813393) (lf 10805813393)) (node (lf 14027448523) (lf 909811795379175450) (lf 14027448523) (lf 14027448523)) (node (lf 2040024) (lf 7969759136447480545306) (lf 2040024) (lf 2040024)) (lf 105562176553024))) (node (node (node (lf 1613957) (lf 1053962168901124186) (lf 1613957) (lf 1613957)) (node (lf 35737416622125) (lf 128649974808634) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 7453340364479616499720) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309881) (lf 8191264192615101841456) (lf 3309881) (lf 3309881))) (node (node (lf 1187857) (lf 963856087936204828) (lf 1187857) (lf 1187857)) (node (lf 106115624206496) (lf 1053958868151468104) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457250336) (lf 7453277316283856453644) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359079)) (node (node (lf 33537051025429) (lf 92365688209448) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 16175128783) (lf 6494001593950499291158) (lf 16175128783) (lf 16175128783)) (lf 864783496492089384)) (node (node (lf 88859811084653856798556166) (lf 1116987273641525292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 936856482484977732) (lf 62127843418185) (lf 62127843418185)) (node (lf 3416479) (lf 7453232291282698944544) (lf 3416479) (lf 3416479)) (lf 1116998268757737479))) (node (node (node (lf 756683911430455428) (lf 136347495727111) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132503030833297) (lf 8265060184905422045248) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696389844703002650) (lf 7969930263337716285448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162439) (lf 7674755369545411149892) (lf 3162439) (lf 3162439))) (node (node (lf 11879456905) (lf 8855392004271011168284) (lf 11879456905) (lf 11879456905)) (node (lf 55531042021443) (lf 123152013983816) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 720658405899026452) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 2214846491) (lf 963862685945610280) (lf 2214846491) (lf 2214846491)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 7305793441184017317910) (lf 202317723467824) (lf 202317723467824)) (lf 1116985075893731368)) (node (node (lf 15637815465) (lf 1116987273641754668) (lf 15637815465) (lf 15637815465)) (node (lf 1080978823360118928) (lf 7674476113383164837896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303)) (lf 9060515912))) (node (node (node (lf 80999653353768227677749252) (lf 7895963154052764991516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532521) (lf 8855401031261475225664) (lf 532521) (lf 532521)) (node (lf 15101304989) (lf 999876089398591500) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 10256777031044682629126) (lf 7895981175048344272936) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 116561924366468) (lf 8486457149184428113996) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803303) (lf 882793492458504212) (lf 136905372803303) (lf 136905372803303)) (lf 3391869)) (node (node (lf 12819095707) (lf 9150620980841263448104) (lf 12819095707) (lf 12819095707)) (node (lf 130306155323533) (lf 9150639029324633423974) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007715) (lf 7231844337501482516506) (lf 1007715) (lf 1007715)) (lf 105562176487482)) (node (node (lf 128654538793098) (lf 117653516124218) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510599237829) (lf 8191029983444245594120) (lf 121510599237829) (lf 121510599237829)) (node (lf 3375389) (lf 7453367402570055188518) (lf 3375389) (lf 3375389)) (lf 112159246549068))))) (node (node (node (node (node (lf 155653) (lf 963886877550231636) (lf 155653) (lf 155653)) (node (lf 1351112876781576234) (lf 128649974579258) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1761367) (lf 7010456377123196321800) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 1044943976341749798) (lf 3178785) (lf 3178785))) (node (node (lf 112711552868493) (lf 774704901707366428) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576050203) (lf 1008911876358930496) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 6272568601973985820684) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 14563860617) (lf 92363809046568) (lf 14563860617) (lf 14563860617)) (node (lf 56630687899719) (lf 9150566957436944203852) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465768) (lf 909820588183601172) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539325)) (node (node (lf 1318945) (lf 94562832302124) (lf 1318945) (lf 1318945)) (node (lf 8707800064226900869260) (lf 909801899774525448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 1044923084815204378) (lf 958565) (lf 958565)) (lf 112159514787898))) (node (node (node (lf 872488965) (lf 117656804687958) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 1008923970718318650) (lf 4228243499) (lf 4228243499)) (node (lf 122060220711062) (lf 1044926382142177288) (lf 122060220711062) (lf 122060220711062)) (node (lf 3375405) (lf 8191264189316566958122) (lf 3375405) (lf 3375405))) (node (node (lf 1695889) (lf 1035913683047759900) (lf 1695889) (lf 1695889)) (node (lf 12953575599) (lf 1008918473160097864) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 7231844329804901122060) (lf 14967070879) (lf 14967070879)) (lf 3408225)) (node (node (lf 85232590957989897477251082) (lf 8265006128515753967656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 1008922871475208276) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 5903651740395191353366) (lf 15906726093) (lf 15906726093)) (lf 1008892087766876188)) (node (node (lf 123708011454621) (lf 8633941012189639344172) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966972619) (lf 127554087247904) (lf 14966972619) (lf 14966972619)) (node (lf 208915397509180) (lf 7674728324857902694426) (lf 208915397509180) (lf 208915397509180)) (lf 981890281211904064))) (node (node (node (lf 1122439) (lf 123154631262304) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 1117024657037197370) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272279) (lf 7969876220142187741192) (lf 15101272279) (lf 15101272279)) (node (lf 3522875) (lf 7453367415764194721854) (lf 3522875) (lf 3522875))) (node (node (lf 2214731785) (lf 1053928081825792028) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 117654455763016) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 8191237151226128269324) (lf 123709890961617) (lf 123709890961617)) (lf 3391851)) (node (node (lf 10478020867438799962124) (lf 7822338313941447966760) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416455883) (lf 8486511197877514797142) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772475599) (lf 7453250300183650320406) (lf 15772475599) (lf 15772475599)) (lf 981877087072370728)) (node (node (lf 1384489) (lf 8265096202707324796972) (lf 1384489) (lf 1384489)) (node (lf 101553310987325458780586000) (lf 999913474740699216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 7305793446681575456800) (lf 3227913) (lf 3227913)) (lf 112159246352456))) (node (node (node (lf 614411) (lf 1053968765970890854) (lf 614411) (lf 614411)) (node (lf 8855301943827497320616) (lf 8043735284817523802176) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122060556427466) (lf 693631310173995020) (lf 122060556427466) (lf 122060556427466)) (node (lf 3408201) (lf 1044953873959813188) (lf 3408201) (lf 3408201))) (node (node (lf 7674638256168252833928) (lf 1008892085149630492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 46734412128261) (lf 126450683117640) (lf 46734412128261) (lf 46734412128261)) (node (lf 195720855199842) (lf 891795194289242132) (lf 195720855199842) (lf 195720855199842)) (lf 3539315)) (node (node (lf 4228112411) (lf 981877084455125032) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 1035951066443448416) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 7674737329858134196246) (lf 16174948529) (lf 16174948529)) (lf 94567328710700)) (node (node (lf 32438747504683) (lf 918839882200645690) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 891787497707831304) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 7305703377987562766374) (lf 3227925) (lf 3227925)) (lf 128652189450312)))) (node (node (node (node (lf 548875) (lf 1008922873824018516) (lf 548875) (lf 548875)) (node (lf 11879686315) (lf 963882476215304250) (lf 11879686315) (lf 11879686315)) (node (lf 52232641470487) (lf 7969687068957837836296) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293473) (lf 8191291208715307974694) (lf 3293473) (lf 3293473))) (node (node (lf 7526974222789667537028) (lf 7822194192156302082076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11585104750433446215706) (lf 9150593972437638709312) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332690001951) (lf 8191029985643268849676) (lf 53332690001951) (lf 53332690001951)) (lf 3424599)) (node (node (lf 14496825494) (lf 981877083783774248) (lf 14496825494) (lf 14496825494)) (node (lf 98531217821735768226848774) (lf 1053954470105088076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549880488) (lf 891820483057057812) (lf 136355549880488) (lf 136355549880488)) (lf 756690508365234204)) (node (node (lf 10625612834976808796176) (lf 1008900880973905964) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1695823) (lf 909804098797781004) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 7674593216869081333786) (lf 991351) (lf 991351)) (lf 123154631229498))) (node (node (node (lf 4630618117) (lf 1117010364392734806) (lf 4630618117) (lf 4630618117)) (node (lf 1450159) (lf 119853479051322) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 7231916385199915925512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 7305793455477668479024) (lf 3211569) (lf 3211569))) (node (node (lf 1302663) (lf 864776895194464284) (lf 1302663) (lf 1302663)) (node (lf 4362592305) (lf 1080976068271767624) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 7231871351402665394188) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 119857237680266) (lf 8855301938875533361192) (lf 119857237680266) (lf 119857237680266)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 7305604289999667413014) (lf 15906480301) (lf 15906480301)) (lf 1080949681536499740)) (node (node (lf 8265006124671624773776) (lf 963864884029227052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1827023) (lf 909820591069544490) (lf 1827023) (lf 1827023)) (node (lf 1818814) (lf 1044943975536443418) (lf 1818814) (lf 1818814)) (lf 105562445217856))) (node (node (node (lf 9740061023700435124228) (lf 1080987065200279648) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645491159056) (lf 981890277923422272) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 7674737322161552801800) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 7674755366246876266558) (lf 3375425) (lf 3375425))) (node (node (lf 5436088337) (lf 8043699236229295472668) (lf 5436088337) (lf 5436088337)) (node (lf 97322144410151951708749891) (lf 1117010363385823304) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976714764496) (lf 7674755338759085572108) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3285391)) (node (node (lf 121506840682637) (lf 9150503887250951602216) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416439491) (lf 1053959967663226966) (lf 120410416439491) (lf 120410416439491)) (node (lf 1892559) (lf 7674638250666331865110) (lf 1892559) (lf 1892559)) (lf 1035920282332479528)) (node (node (lf 3288670217) (lf 8265105209906579554348) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353743) (lf 5534653800828964536328) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 7453376406470775062560) (lf 3178765) (lf 3178765)) (lf 117656804573256))) (node (node (node (lf 1663115) (lf 1080992562758418538) (lf 1663115) (lf 1663115)) (node (lf 8855301943827363070096) (lf 8634031095177303195712) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122060489179290) (lf 792710503452540940) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244363) (lf 1044953874094030918) (lf 3244363) (lf 3244363))) (node (node (lf 5570256915) (lf 9150620974244193681436) (lf 5570256915) (lf 5570256915)) (node (lf 117111747289283) (lf 1053968763756265544) (lf 117111747289283) (lf 117111747289283)) (node (lf 1612353544697692198) (lf 882790193923571732) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3424633)) (node (node (lf 6375858207) (lf 1008898682219397160) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920055308) (lf 9150621011627589025888) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085497268139327664) (lf 1044946174291296278) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 981879286095626284)) (node (node (lf 58827831861283) (lf 1008911876090232890) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 6124994647185017716744) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 1044931881713664038) (lf 3326231) (lf 3326231)) (lf 136348502523976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958870366240852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1117004865827602490) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881991) (lf 7453205256490795139080) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260711) (lf 7969786166841337839658) (lf 3260711) (lf 3260711))) (node (node (lf 253969) (lf 8855211860285916020764) (lf 253969) (lf 253969)) (node (lf 4362575917) (lf 1116998268758032448) (lf 4362575917) (lf 4362575917)) (node (lf 15101321435) (lf 7231817308207136849932) (lf 15101321435) (lf 15101321435)) (lf 3473755)) (node (node (lf 32437673631771) (lf 1053934678895444008) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023044291) (lf 9150639015030982262860) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630370142498865194) (lf 909835981346619412) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 864776899690758172)) (node (node (lf 123705863954589) (lf 1080958476085575724) (lf 123705863954589) (lf 123705863954589)) (node (lf 5302214727) (lf 765696606900404250) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 6494019610548032061466) (lf 2039929) (lf 2039929)) (lf 131950724382778))) (node (node (node (lf 13221568645) (lf 119856096378970) (lf 13221568645) (lf 13221568645)) (node (lf 1433767) (lf 1117012562409111610) (lf 1433767) (lf 1433767)) (node (lf 53332287332425) (lf 1044931879700398088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211577) (lf 7674737344151785357360) (lf 3211577) (lf 3211577))) (node (node (lf 1695903) (lf 9150449837458353291292) (lf 1695903) (lf 1695903)) (node (lf 4362477601) (lf 1008922871206674504) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 7231889365801174908940) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)) (node (node (lf 18143888236557) (lf 963862685005971496) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852041) (lf 1117009263874310228) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175161551) (lf 8191048005539336503318) (lf 16175161551) (lf 16175161551)) (lf 774711504212951080)) (node (node (lf 1417349) (lf 1035922479140896812) (lf 1417349) (lf 1417349)) (node (lf 62127843434573) (lf 909831586185822270) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227907) (lf 1044946174559731738) (lf 3227907) (lf 3227907)) (lf 1053947875249963072))) (node (node (node (lf 9740205152083120300038) (lf 128652189450340) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 106114751766697) (lf 1053947873035092032) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232909905947) (lf 7969903241739952013320) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457347) (lf 7674737355146901635140) (lf 3457347) (lf 3457347))) (node (node (lf 11879456909) (lf 8855355975473992138780) (lf 11879456909) (lf 11879456909)) (node (lf 111063963566275) (lf 1053962166686400584) (lf 111063963566275) (lf 111063963566275)) (node (lf 1013430876934635680) (lf 1044949472155140108) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457393)) (node (node (lf 120956816408716) (lf 8855392010868080934952) (lf 120956816408716) (lf 120956816408716)) (node (lf 8634004080183119200394) (lf 9150639020528540401750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 24696987728) (lf 7453340372176197894166) (lf 24696987728) (lf 24696987728)) (lf 1080956278606266408)) (node (node (lf 128104984289447) (lf 9150566939844758159404) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353681) (lf 7231754255613330292744) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 8191264183819008819232) (lf 3293453) (lf 3293453)) (lf 123154362794056))) (node (node (node (lf 24740957888517) (lf 7084306414808068325404) (lf 24740957888517) (lf 24740957888517)) (node (lf 974887) (lf 8265105220901695832128) (lf 974887) (lf 974887)) (node (lf 14832853149) (lf 909804095509004300) (lf 14832853149) (lf 14832853149)) (node (lf 3490125) (lf 1044953874765119568) (lf 3490125) (lf 3490125))) (node (node (lf 10182981046450943836164) (lf 774711499716657192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 112163408068740) (lf 1117021358502264904) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 972862187813158932) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 12819112095) (lf 1035920280117870632) (lf 12819112095) (lf 12819112095)) (node (lf 130306155323589) (lf 1080992560946430052) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007735) (lf 6125039693076896153626) (lf 1007735) (lf 1007735)) (lf 1080958477897957420)) (node (node (lf 95669055742090) (lf 1116998268757737530) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308436063486623764) (lf 7305586267904576503816) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277083) (lf 7674701309857208188966) (lf 3277083) (lf 3277083)) (lf 963882479772155980)))) (node (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 116554944118842) (lf 3288719403) (lf 3288719403)) (node (lf 122060287959238) (lf 7305658325498614562824) (lf 122060287959238) (lf 122060287959238)) (node (lf 3195179) (lf 1044942877098541098) (lf 3195179) (lf 3195179))) (node (node (lf 1187979) (lf 954848888547131420) (lf 1187979) (lf 1187979)) (node (lf 4362592315) (lf 9150666030031676768320) (lf 4362592315) (lf 4362592315)) (node (lf 15101321375) (lf 7969687071156861091852) (lf 15101321375) (lf 15101321375)) (lf 3277151)) (node (node (lf 50031738740763) (lf 7527136365566029725736) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035945575395639430) (lf 8634040113371674230868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 972888576092618772) (lf 15906726059) (lf 15906726059)) (lf 954848892238331932)) (node (node (lf 12953329821) (lf 7822284272944942678060) (lf 12953329821) (lf 12953329821)) (node (lf 14027448519) (lf 792721503199559712) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 7453277323980437848090) (lf 1007723) (lf 1007723)) (lf 918839886428602432))) (node (node (node (lf 73735) (lf 1080983766665396314) (lf 73735) (lf 73735)) (node (lf 62125695688745) (lf 136347495727162) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622509781) (lf 7674701293364533772296) (lf 123709622509781) (lf 123709622509781)) (node (lf 3359035) (lf 1044946176036126768) (lf 3359035) (lf 3359035))) (node (node (lf 1140957193) (lf 981870486714122268) (lf 1140957193) (lf 1140957193)) (node (lf 12953567408) (lf 1080980466318344264) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401054597152) (lf 7674638245168773726220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408231)) (node (node (lf 18143888187405) (lf 1035920280117641256) (lf 18143888187405) (lf 18143888187405)) (node (lf 50033081294923) (lf 9150639019429028773972) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175128751) (lf 7305658333195195957270) (lf 16175128751) (lf 16175128751)) (lf 92368037019688)) (node (node (lf 95668787273862) (lf 7822338316140471222316) (lf 95668787273862) (lf 95668787273862)) (node (lf 62128917192781) (lf 936856482887630916) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7453250305681208459296) (lf 3482023) (lf 3482023)) (lf 1116998269764829248))) (node (node (node (lf 1138699) (lf 136348502524004) (lf 1138699) (lf 1138699)) (node (lf 106114751733905) (lf 918839883811356736) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765696389844702937114) (lf 1044949471886704648) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227975) (lf 1044946177378304068) (lf 3227975) (lf 3227975))) (node (node (lf 14026940553) (lf 9150539909450900865052) (lf 14026940553) (lf 14026940553)) (node (lf 46734412161093) (lf 1035951066443415624) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 747680004065902612) (lf 6913024067) (lf 6913024067)) (lf 3391859)) (node (node (lf 2214846487) (lf 8634040089182418419752) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 1117012562409193562) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 7453367393773962166294) (lf 202317723467824) (lf 202317723467824)) (lf 94567328596012)) (node (node (lf 15637749897) (lf 9150620983040286703660) (lf 15637749897) (lf 15637749897)) (node (lf 8855446076609906966672) (lf 1044912088490803208) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260687) (lf 7674611237864660615206) (lf 3260687) (lf 3260687)) (lf 6711476235))) (node (node (node (lf 81000833945388945089052676) (lf 8264898035527627112476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 991297) (lf 9150548936441364922432) (lf 991297) (lf 991297)) (node (lf 14832804045) (lf 127552744226828) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 14429708439) (lf 8264916056523206393896) (lf 14429708439) (lf 14429708439)) (node (lf 1630279) (lf 8634031101774372962380) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 891800691847462932) (lf 132506789404841) (lf 132506789404841)) (lf 3416479)) (node (node (lf 14966579355) (lf 8855491090059883266088) (lf 14966579355) (lf 14966579355)) (node (lf 121509793800333) (lf 9150666050922397696102) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 7305631313796454940698) (lf 1007699) (lf 1007699)) (lf 105562444922938)) (node (node (lf 1417261) (lf 119852807815226) (lf 1417261) (lf 1417261)) (node (lf 14765719765) (lf 5903651732698609958920) (lf 14765719765) (lf 14765719765)) (node (lf 3490077) (lf 7674728331454972461094) (lf 3490077) (lf 3490077)) (lf 1053954472319729740))))) (node (node (node (node (node (lf 286725) (lf 963886877818667092) (lf 286725) (lf 286725)) (node (lf 11068316686594672508940) (lf 131948912115770) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232775721031) (lf 7305604282303086018568) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211553) (lf 7674755353052736733222) (lf 3211553) (lf 3211553))) (node (node (lf 112710479093893) (lf 7084324429206577840156) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104751533025091626) (lf 8486511185782886891584) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 14563942537) (lf 918826688061063208) (lf 14563942537) (lf 14563942537)) (node (lf 56630151012419) (lf 1008918473428697164) (lf 56630151012419) (lf 56630151012419)) (node (lf 131957033582760) (lf 972870983906312212) (lf 131957033582760) (lf 131957033582760)) (lf 3383707)) (node (node (lf 53328528793629) (lf 918828887084318764) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854109071898132620) (lf 936823497136144392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 6272640667264605274138) (lf 958549) (lf 958549)) (lf 116557561364538))) (node (node (node (lf 1409359877) (lf 1035945571099918422) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 117654455763002) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 7305676339897124077576) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 1044949474168406058) (lf 3457325) (lf 3457325))) (node (node (lf 1302667) (lf 1053928081825677340) (lf 1302667) (lf 1302667)) (node (lf 12953575583) (lf 112156897542216) (lf 12953575583) (lf 12953575583)) (node (lf 14967038159) (lf 7305631306099873546252) (lf 14967038159) (lf 14967038159)) (lf 3440993)) (node (node (lf 120407194837147) (lf 864783494143279144) (lf 120407194837147) (lf 120407194837147)) (node (lf 40136939708425) (lf 8486511196778003169364) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 6125012669280108625942) (lf 15906726061) (lf 15906726061)) (lf 85771235917852)) (node (node (lf 12953329809) (lf 9150449846254446313516) (lf 12953329809) (lf 12953329809)) (node (lf 1695947) (lf 909818392046288934) (lf 1695947) (lf 1695947)) (node (lf 1941725) (lf 1044942876024799258) (lf 1941725) (lf 1941725)) (lf 1008911878707740736))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 918839882200711232) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 8191237149027105013768) (lf 16711885015) (lf 16711885015)) (node (lf 3162431) (lf 7674728344649111994430) (lf 3162431) (lf 3162431))) (node (node (lf 3288473609) (lf 1080949679992668188) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1035945568885194824) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 1044942875085275148) (lf 123709890961569) (lf 123709890961569)) (lf 3441003)) (node (node (lf 88521223397517) (lf 8265060171711282511912) (lf 88521223397517) (lf 88521223397517)) (node (lf 120410282221763) (lf 8634085150467459645526) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772475567) (lf 7674611229068567592982) (lf 15772475567) (lf 15772475567)) (lf 1008898684568207400)) (node (node (lf 3288670247) (lf 954857685714108460) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 127557845295192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 7453367399271520305184) (lf 3260681) (lf 3260681)) (lf 112159514787912))) (node (node (node (lf 1155211) (lf 1080990363466727526) (lf 1155211) (lf 1155211)) (node (lf 8855234388183685070992) (lf 8265096213702441074752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122060556427418) (lf 720652908340871180) (lf 122060556427418) (lf 122060556427418)) (node (lf 3424585) (lf 1044957172494745668) (lf 3424585) (lf 3424585))) (node (node (lf 1543675923) (lf 9150593952646429409308) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150469) (lf 128649974808648) (lf 55530505150469) (lf 55530505150469)) (node (lf 195720855199812) (lf 909809593067159572) (lf 195720855199812) (lf 195720855199812)) (lf 3252619)) (node (node (lf 6375596059) (lf 8486484150990983086120) (lf 6375596059) (lf 6375596059)) (node (lf 1495239061920104516) (lf 1053965465221365856) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057856721) (lf 7969885235038023893014) (lf 132507057856721) (lf 132507057856721)) (lf 918828891312324652)) (node (node (lf 32438613270563) (lf 954868679756480570) (lf 32438613270563) (lf 32438613270563)) (node (lf 5704933443) (lf 909801896485748744) (lf 5704933443) (lf 5704933443)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391)) (lf 131948912115719)))) (node (node (node (node (lf 286739) (lf 1008922874092453972) (lf 286739) (lf 286739)) (node (lf 11611234445) (lf 981896874993221690) (lf 11611234445) (lf 11611234445)) (node (lf 52232641372183) (lf 1044919785072312328) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 1044949473899970598) (lf 3162407) (lf 3162407))) (node (node (lf 7527046280383705464964) (lf 774704904525938716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575931) (lf 1035933474257403968) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393488019486) (lf 6125012663782550487052) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359067)) (node (node (lf 14496743560) (lf 1008898681950650408) (lf 14496743560) (lf 14496743560)) (node (lf 98531217821735768159698950) (lf 1080976068271964236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 909834881834975252) (lf 1925227) (lf 1925227)) (lf 756690508633669660)) (node (node (lf 10625756950164884652048) (lf 94564711350316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436465227) (lf 936825696562053132) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7969741122048971030554) (lf 7986798679) (lf 7986798679)) (lf 9060515898))) (node (node (node (lf 4630683653) (lf 1008926172358901850) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 1035947767908483130) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 7305703361494888349704) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 7453367408067613327408) (lf 3244337) (lf 3244337))) (node (node (lf 1433735) (lf 7822284264148849655836) (lf 1433735) (lf 1433735)) (node (lf 4362592289) (lf 1117004865827602504) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 7453232280287582666764) (lf 53332690018385) (lf 53332690018385)) (lf 3375461)) (node (node (lf 119857371897994) (lf 9150449844055423057960) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852101) (lf 1035944469373681748) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994218401956012) (lf 7453178242589612261398) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1080949681804935196)) (node (node (lf 2886000675) (lf 981879282807144492) (lf 2886000675) (lf 2886000675)) (node (lf 1712209) (lf 936842188833816618) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 7674755346455666966554) (lf 3162371) (lf 3162371)) (lf 1035933476472012864))) (node (node (node (lf 9740205138888510980100) (lf 1117015861950873696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 1008911876090298432) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 7969885227341442498568) (lf 16711950553) (lf 16711950553)) (node (lf 3408193) (lf 7969903271426765963326) (lf 3408193) (lf 3408193))) (node (node (lf 5436219409) (lf 8265060165114212745244) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 1008926169741606984) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 8191264172823892541452) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375473)) (node (node (lf 87971467575436) (lf 7896161319033439420456) (lf 87971467575436) (lf 87971467575436)) (node (lf 129206509461699) (lf 1080981565830103126) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892527) (lf 8191147084731138834454) (lf 1892527) (lf 1892527)) (lf 1035920282600914984)) (node (node (lf 11879653543) (lf 963864884968865836) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353741) (lf 5682227753418909384712) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195149) (lf 7674737335355692335136) (lf 3195149) (lf 3195149)) (lf 117657073008712))) (node (node (node (lf 1155085) (lf 1117021359777448042) (lf 1155085) (lf 1155085)) (node (lf 516135) (lf 8855392024062220468288) (lf 516135) (lf 516135)) (node (lf 15101305051) (lf 855760899175251980) (lf 15101305051) (lf 15101305051)) (node (lf 3342667) (lf 1044957172628963398) (lf 3342667) (lf 3342667))) (node (node (lf 46731190509587) (lf 9150638988642703196188) (lf 46731190509587) (lf 46731190509587)) (node (lf 117111747289221) (lf 1080990361923141704) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 891797393312530452) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 8634085125178692206632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912724082885) (lf 9150639026026098540640) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 8191291199919214952470) (lf 974965) (lf 974965)) (lf 1008900883859898412)) (node (node (lf 90068884478223274941366282) (lf 105559827677242) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 6493929528659879837704) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 7231979452087373643814) (lf 3162395) (lf 3162395)) (lf 136348770959432)))) (node (node (node (node (lf 1106053) (lf 1080980467862077524) (lf 1106053) (lf 1106053)) (node (lf 15906218125) (lf 963886874261880890) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881943) (lf 7674566185375712411656) (lf 122610110881943) (lf 122610110881943)) (node (lf 3309863) (lf 7453340383171314171946) (lf 3309863) (lf 3309863))) (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 4362575901) (lf 9150620994035402981440) (lf 4362575901) (lf 4362575901)) (node (lf 123710025195679) (lf 7305604284502109274124) (lf 123710025195679) (lf 123710025195679)) (lf 3490139)) (node (node (lf 32437539397651) (lf 1080956277062320168) (lf 32437539397651) (lf 32437539397651)) (node (lf 127008023109831) (lf 9150666036628746534988) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630370142498668586) (lf 936857579513495572) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 85770967253020)) (node (node (lf 12953329823) (lf 1116987273641410604) (lf 12953329823) (lf 12953329823)) (node (lf 6375989323) (lf 855768599447978010) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 7305676349792728727578) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348502523962))) (node (node (node (lf 1155205) (lf 1035947770391609434) (lf 1155205) (lf 1155205)) (node (lf 1564847) (lf 123152013983802) (lf 1564847) (lf 1564847)) (node (lf 66526963769429) (lf 7231979435594699227144) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227961) (lf 7674755358550294872112) (lf 3227961) (lf 3227961))) (node (node (lf 1695919) (lf 918820090991411228) (lf 1695919) (lf 1695919)) (node (lf 11806208975238779502624) (lf 116554944118856) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457315920) (lf 7453250294686092181516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506533)) (node (node (lf 33537319477275) (lf 981877083783888936) (lf 33537319477275) (lf 33537319477275)) (node (lf 12101460473106039095364) (lf 8634112170965712289876) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175161519) (lf 7453205264187376533526) (lf 16175161519) (lf 16175161519)) (lf 92368036905000)) (node (node (lf 11544100996) (lf 1053936877918814252) (lf 11544100996) (lf 11544100996)) (node (lf 62128917192783) (lf 909831586588475454) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293443) (lf 1044949473094664218) (lf 3293443) (lf 3293443)) (lf 1080969472745799744))) (node (node (node (lf 9731907717) (lf 131950455947364) (lf 9731907717) (lf 9731907717)) (node (lf 106114751766673) (lf 1080969471201968192) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821))) (node (node (lf 14026940557) (lf 9150503880653881835548) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 1080983764853276744) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1044953870201716748) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 120957017759884) (lf 9150539916047970631720) (lf 120957017759884) (lf 120957017759884)) (node (lf 8634058124478226456714) (lf 9150666042126304673878) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 24696987696) (lf 7674701301061115166742) (lf 24696987696) (lf 24696987696)) (lf 1080956278874701864)) (node (node (lf 128104447402121) (lf 1008900881242652716) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670284) (lf 7305541231908302716936) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3162383) (lf 1044946174962384928) (lf 3162383) (lf 3162383)) (lf 123154631229512))) (node (node (node (lf 42334217674757) (lf 756690504137375772) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228177943) (lf 963875880085143616) (lf 4228177943) (lf 4228177943)) (node (lf 15101305045) (lf 936825693675880460) (lf 15101305045) (lf 15101305045)) (node (lf 3539277) (lf 1044957173300052048) (lf 3539277) (lf 3539277))) (node (node (lf 1237015) (lf 7527046293573482151976) (lf 1237015) (lf 1237015)) (node (lf 116561454579844) (lf 1117024657037197384) (lf 116561454579844) (lf 116561454579844)) (node (lf 15503777959) (lf 792721498568917012) (lf 15503777959) (lf 15503777959)) (lf 3219847)) (node (node (lf 14966595743) (lf 1080956277062664232) (lf 14966595743) (lf 14966595743)) (node (lf 114912724033677) (lf 1117021358502264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 6493974574551758274586) (lf 974947) (lf 974947)) (lf 1116987274648551468)) (node (node (lf 1053937981860438154) (lf 112155286896698) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544308434414017740820) (lf 7453160220494521352200) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293467) (lf 1044939578295173158) (lf 3293467) (lf 3293467)) (lf 981896878281670732)))) (node (node (node (node (lf 1597579) (lf 981902375839809622) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 1053958868151468090) (lf 3288719399) (lf 3288719399)) (node (lf 122060287959190) (lf 7453232278088559411208) (lf 122060287959190) (lf 122060287959190)) (node (lf 3244331) (lf 7674737340853250474026) (lf 3244331) (lf 3244331))) (node (node (lf 1187975) (lf 981870486714007580) (lf 1187975) (lf 1187975)) (node (lf 4228341807) (lf 954875276826345544) (lf 4228341807) (lf 4228341807)) (node (lf 122610245099727) (lf 1044919785340747788) (lf 122610245099727) (lf 122610245099727)) (lf 3318163)) (node (node (lf 50031738707987) (lf 7822284270745919422504) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035945575865442438) (lf 8855401042256591503444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772246187) (lf 999910174259494932) (lf 15772246187) (lf 15772246187)) (lf 963856091493089308)) (node (node (lf 15100813469) (lf 8265006130714777223212) (lf 15100813469) (lf 15100813469)) (node (lf 14966989007) (lf 909815093511405600) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 7969786158045244817434) (lf 1007707) (lf 1007707)) (lf 954868683179196480))) (node (node (node (lf 188423) (lf 1117012563415990362) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 1117019159478976570) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762043093) (lf 7305793433487435923464) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440955) (lf 1044949474571059248) (lf 3440955) (lf 3440955))) (node (node (lf 2214731789) (lf 1008892084880998428) (lf 2214731789) (lf 2214731789)) (node (lf 12953567392) (lf 1117009263874179144) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179345) (lf 7453340366678639755276) (lf 123710025179345) (lf 123710025179345)) (lf 3424615)) (node (node (lf 33537319477269) (lf 1053934678895558696) (lf 33537319477269) (lf 33537319477269)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974479) (lf 7453232285785140805654) (lf 1974479) (lf 1974479)) (lf 954855489039663144)) (node (node (lf 126455112851590) (lf 918828888695078956) (lf 126455112851590) (lf 126455112851590)) (node (lf 62127843418129) (lf 127556503167044) (lf 62127843418129) (lf 62127843418129)) (node (lf 3383707) (lf 7453277327278972731424) (lf 3383707) (lf 3383707)) (lf 1116998268757737483))) (node (node (node (lf 106507) (lf 136347495727115) (lf 106507) (lf 106507)) (node (lf 132504104607913) (lf 8633995066380284166208) (lf 132504104607913) (lf 132504104607913)) (node (lf 12765696388194831515674) (lf 1044953869933281288) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260743) (lf 7969930296323065118788) (lf 3260743) (lf 3260743))) (node (node (lf 11879587985) (lf 9150548916650155622428) (lf 11879587985) (lf 11879587985)) (node (lf 55530505183301) (lf 1053965465221333064) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 765694402843820052) (lf 6913024035) (lf 6913024035)) (lf 3424627)) (node (node (lf 4228128799) (lf 8855401018067335692328) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177961) (lf 7674728322658879438870) (lf 16175177961) (lf 16175177961)) (lf 864785695515344940)) (node (node (lf 128104984289417) (lf 9150638997438796218412) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898670224) (lf 693629111150739464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293455) (lf 8191120071929467584550) (lf 3293455) (lf 3293455)) (lf 9328951368))) (node (node (node (lf 81000834017446539126980612) (lf 756690506016423964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 991273) (lf 8265123235300205346880) (lf 991273) (lf 991273)) (node (lf 14832803997) (lf 5682272791614206427148) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 117658348609670) (lf 774711501595705384) (lf 117658348609670) (lf 117658348609670)) (node (lf 47833655337027) (lf 8855392030659290234956) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835915945) (lf 909815090625380372) (lf 136904835915945) (lf 136904835915945)) (lf 3441021)) (node (node (lf 12819095703) (lf 9150638995239772962856) (lf 12819095703) (lf 12819095703)) (node (lf 130305886822541) (lf 9150666053121420951658) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7453205266386399789082) (lf 811091) (lf 811091)) (lf 9060286522)) (node (node (lf 33538393350187) (lf 123151745351738) (lf 33538393350187) (lf 33538393350187)) (node (lf 14497259716) (lf 6125012661583527231496) (lf 14497259716) (lf 14497259716)) (node (lf 3522845) (lf 7453376409769309945894) (lf 3522845) (lf 3522845)) (lf 1080976070084001868))))) (node (node (node (node (node (lf 548869) (lf 981901276059746388) (lf 548869) (lf 548869)) (node (lf 1351112876580225036) (lf 136347495497786) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 52232775720983) (lf 7453178234893030866952) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 8191264187117543702566) (lf 3244321) (lf 3244321))) (node (node (lf 112711552966797) (lf 774704902646890524) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751533025091610) (lf 8634085138372831739968) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332690034767) (lf 7305586270103599759372) (lf 53332690034767) (lf 53332690034767)) (lf 3359063)) (node (node (lf 10738647176) (lf 954855485616898088) (lf 10738647176) (lf 10738647176)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093864) (lf 909823886718533652) (lf 136355080093864) (lf 136355080093864)) (lf 9328607239)) (node (node (lf 53328528777233) (lf 954857684640153644) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854107422429315212) (lf 855760902866583564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 6494001596149522546714) (lf 8121147495) (lf 8121147495)) (lf 117657073008698))) (node (node (node (lf 4630585349) (lf 1053959969877868630) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 1117010363385823290) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 7453250292487068925960) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522861) (lf 1044953872214982698) (lf 3522861) (lf 3522861))) (node (node (lf 1433739) (lf 1080949679992553500) (lf 1433739) (lf 1433739)) (node (lf 105565935485086) (lf 1035940071326974024) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967038111) (lf 7453205258689818394636) (lf 14967038111) (lf 14967038111)) (lf 3473761)) (node (node (lf 86871888846986) (lf 8486367057400671240232) (lf 86871888846986) (lf 86871888846986)) (node (lf 48933703852103) (lf 8634085149367948017748) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177933) (lf 6272586621870053474326) (lf 16175177933) (lf 16175177933)) (lf 1035913685531148316)) (node (node (lf 15101075617) (lf 918828887084433452) (lf 15101075617) (lf 15101075617)) (node (lf 14966972615) (lf 909818392448942118) (lf 14966972615) (lf 14966972615)) (node (lf 1933532) (lf 7674737332057157451802) (lf 1933532) (lf 1933532)) (lf 1008911878976176192))) (node (node (node (lf 1368199) (lf 1053965467167572064) (lf 1368199) (lf 1368199)) (node (lf 91880723694654925561987088) (lf 954868679756546112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 1044942874816839688) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211583) (lf 1044942878440718398) (lf 3211583) (lf 3211583))) (node (node (lf 5435957257) (lf 1116978477548503068) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 1053959967663112264) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 7453376395475658784780) (lf 123709890896033) (lf 123709890896033)) (lf 3457387)) (node (node (lf 121506840682651) (lf 918826689671823400) (lf 121506840682651) (lf 121506840682651)) (node (lf 129206375243971) (lf 8855446079352376918102) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925327) (lf 8191120063133374562326) (lf 1925327) (lf 1925327)) (lf 1008898684836642856)) (node (node (lf 26940786663433) (lf 8634031084182186917932) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298487312) (lf 127557845344344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 7674728328156437577760) (lf 3293449) (lf 3293449)) (lf 116557292929096))) (node (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320592) (lf 954868680830386240) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999920078253801626) (lf 747674506507747340) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490121) (lf 7969930297422576746566) (lf 3490121) (lf 3490121))) (node (node (lf 1812111379) (lf 1080949679992897564) (lf 1812111379) (lf 1812111379)) (node (lf 55531042021381) (lf 131948912345160) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 747682203089190932) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 4228112407) (lf 8634058103580927934504) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104460) (lf 1080987063388242016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057660081) (lf 7674755344256643710998) (lf 132507057660081) (lf 132507057660081)) (lf 954857688331354156)) (node (node (lf 58827831877675) (lf 963875879145439290) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 936823494652624904) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 7674638259462424887334) (lf 3227927) (lf 3227927)) (lf 131948912115723)))) (node (node (node (node (lf 548883) (lf 116557293060180) (lf 548883) (lf 548883)) (node (lf 11879686285) (lf 112156897542202) (lf 11879686285) (lf 11879686285)) (node (lf 103367511432038939215151174) (lf 7231844327605877866504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 1044953871946547238) (lf 3211559) (lf 3211559))) (node (node (lf 7527046286980976582794) (lf 8486276978811053899804) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124077) (lf 1053947873035321408) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735)) (lf 3391835)) (node (node (lf 14496825480) (lf 92365688094760) (lf 14496825480) (lf 14496825480)) (node (lf 118211393151171) (lf 1117004865827799116) (lf 118211393151171) (lf 118211393151171)) (node (lf 58830516477995) (lf 936856480001851412) (lf 58830516477995) (lf 58830516477995)) (lf 774704907143184412)) (node (node (lf 10625756967207516225552) (lf 1035922479140782124) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436465223) (lf 972854493581082636) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 8191102050933888303130) (lf 974951) (lf 974951)) (lf 9328951354))) (node (node (node (lf 9463472261) (lf 1008926172627337306) (lf 9463472261) (lf 9463472261)) (node (lf 1433771) (lf 1053962166686400570) (lf 1433771) (lf 1433771)) (node (lf 66526963769431) (lf 7453277314084833198088) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 7674728336952530599984) (lf 3309873) (lf 3309873))) (node (node (lf 1695879) (lf 8265006121918684200988) (lf 1695879) (lf 1695879)) (node (lf 35738356162593) (lf 963886874261880904) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 7674593209172499939340) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 1286173) (lf 918826688061177896) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 1053958868151599188) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175161575) (lf 7674539171474529533974) (lf 16175161575) (lf 16175161575)) (lf 1116978478555529244)) (node (node (lf 1417385) (lf 1008900880974020652) (lf 1417385) (lf 1417385)) (node (lf 44535523156041) (lf 855780694075883568) (lf 44535523156041) (lf 44535523156041)) (node (lf 3187075) (lf 7969903251635556663322) (lf 3187075) (lf 3187075)) (lf 1035933476740448320))) (node (node (node (lf 79791760605864921497911300) (lf 1117015862219309152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783081) (lf 105559827742784) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867454570708) (lf 1044943974328483848) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522881) (lf 1044946176975650878) (lf 3522881) (lf 3522881))) (node (node (lf 9731940489) (lf 918820092602056732) (lf 9731940489) (lf 9731940489)) (node (lf 13624713411) (lf 119853479051336) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 7969930265536739541004) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408241)) (node (node (lf 120957017759898) (lf 8265096200508301541416) (lf 120957017759898) (lf 120957017759898)) (node (lf 129207314768067) (lf 1117010363385938006) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080992568866095278) (lf 7231979443291280621590) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 1053934680841994280)) (node (node (lf 11342766217) (lf 8634040091381441675308) (lf 11342766217) (lf 11342766217)) (node (lf 123709085556881) (lf 5903588682303826657288) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 1044943975939096608) (lf 3244301) (lf 3244301)) (lf 119855827861576))) (node (node (node (lf 24740957921293) (lf 1117024658043895920) (lf 24740957921293) (lf 24740957921293)) (node (lf 516119) (lf 9150539929242110165056) (lf 516119) (lf 516119)) (node (lf 14832853205) (lf 882782497342128140) (lf 14832853205) (lf 14832853205)) (node (lf 3440973) (lf 8191291228506517274698) (lf 3440973) (lf 3440973))) (node (node (lf 46731190509573) (lf 9150666010240467468316) (lf 46731190509573) (lf 46731190509573)) (node (lf 116561924366530) (lf 1117019159478976584) (lf 116561924366530) (lf 116561924366530)) (node (lf 15638257863) (lf 909811792090447892) (lf 15638257863) (lf 15638257863)) (lf 3473785)) (node (node (lf 10805829787) (lf 8855446054063609479208) (lf 10805829787) (lf 10805829787)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 1044949472826228758) (lf 958563) (lf 958563)) (lf 94567060504620)) (node (node (lf 90068884532267570048622602) (lf 1035933474257109050) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 7305766428382346068006) (lf 3195163) (lf 3195163)) (lf 954875280248963148)))) (node (node (node (node (lf 1138821) (lf 1080980468130512980) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 981901273039798330) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 7010510420318724866056) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326247) (lf 7674728333653995716650) (lf 3326247) (lf 3326247))) (node (node (lf 647199) (lf 864776894657544220) (lf 647199) (lf 647199)) (node (lf 4094009373) (lf 8855491103254022799424) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 7453178237092054122508) (lf 15101321431) (lf 15101321431)) (lf 3539291)) (node (node (lf 50031738724379) (lf 1116985074618155048) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 8265105231896812109908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355992207350703931434) (lf 127556636950548) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 85771235688476)) (node (node (lf 15100813471) (lf 864785691287486508) (lf 15100813471) (lf 15100813471)) (node (lf 6375989319) (lf 909811794976522266) (lf 6375989319) (lf 6375989319)) (node (lf 2040040) (lf 7453250302382673575962) (lf 2040040) (lf 2040040)) (lf 136348770959418))) (node (node (node (lf 13221601413) (lf 1053962168632688730) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1117015860944044090) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277113) (lf 7969903263730184568880) (lf 3277113) (lf 3277113))) (node (node (lf 7600842271574581133446) (lf 954848888547246108) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691323553) (lf 1035944469373550664) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315872) (lf 7969759128750899150860) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539301)) (node (node (lf 15944730714125) (lf 1008898681950765096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039078920) (lf 8855473099850629562452) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974503) (lf 6272640665065582018582) (lf 1974503) (lf 1974503)) (lf 92368305340456)) (node (node (lf 6912548903) (lf 1080958476085690412) (lf 6912548903) (lf 6912548903)) (node (lf 53331750395977) (lf 127556100464702) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 1044953871141240858) (lf 3318163) (lf 3318163)) (lf 1080969473014235200))) (node (node (node (lf 11342585993) (lf 131950724382820) (lf 11342585993) (lf 11342585993)) (node (lf 132504104607917) (lf 1116998268757803072) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765696389844703002698) (lf 1044946173351772168) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227973) (lf 1044943978355015748) (lf 3227973) (lf 3227973))) (node (node (lf 10805715081) (lf 954848889621086236) (lf 10805715081) (lf 10805715081)) (node (lf 46734412128323) (lf 1117012562409111624) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 693636807732150292) (lf 7181475939) (lf 7181475939)) (lf 3506545)) (node (node (lf 1302559) (lf 8265105207707556298792) (lf 1302559) (lf 1302559)) (node (lf 8634058123378647646346) (lf 1008926170010091610) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723467824) (lf 1044939577221431318) (lf 202317723467824) (lf 202317723467824)) (lf 1116985075625295912)) (node (node (lf 11879653513) (lf 9150593961442522431532) (lf 11879653513) (lf 11879653513)) (node (lf 1008921229322190992) (lf 7453115184498247565320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211535) (lf 1044949473497317408) (lf 3211535) (lf 3211535)) (lf 6711476231))) (node (node (node (lf 42334217805837) (lf 7822176177757792567324) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396180759831953430) (lf 8634040102376557953088) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 15101305037) (lf 972854491231715340) (lf 15101305037) (lf 15101305037)) (lf 3178833)) (node (node (lf 5838725143) (lf 7822194198753371848744) (lf 5838725143) (lf 5838725143)) (node (lf 954875284410613892) (lf 954875277900152908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558852591782) (lf 855771894291628052) (lf 127558852591782) (lf 127558852591782)) (lf 3375485)) (node (node (lf 10671579287) (lf 1116985074618499112) (lf 10671579287) (lf 10671579287)) (node (lf 121510062301325) (lf 1117024657037197412) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931)) (lf 1116987274916986924)) (node (node (lf 1053937981860438154) (lf 116553870278714) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544308436063486509076) (lf 7674521149379438624776) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326235) (lf 7305793449980110340134) (lf 3326235) (lf 3326235)) (lf 1008918476045942860)))) (node (node (node (node (lf 106661890015364) (lf 1008923973335646294) (lf 106661890015364) (lf 106661890015364)) (node (lf 4228259887) (lf 1117009263874179130) (lf 4228259887) (lf 4228259887)) (node (lf 118761685827734) (lf 7674593206973476683784) (lf 118761685827734) (lf 118761685827734)) (node (lf 3260715) (lf 7674755355251759988778) (lf 3260715) (lf 3260715))) (node (node (lf 1302673) (lf 1008892084880883740) (lf 1302673) (lf 1302673)) (node (lf 4228341791) (lf 963882476215304264) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 6493974566855176880140) (lf 14967070935) (lf 14967070935)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 7896071247040891846696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486466157489704943750) (lf 9150548947436481200212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129758144315562) (lf 127557308121108) (lf 129758144315562) (lf 129758144315562)) (lf 981870490002604060)) (node (node (lf 106113677893777) (lf 864785693166534700) (lf 106113677893777) (lf 106113677893777)) (node (lf 1712335) (lf 909815093914058784) (lf 1712335) (lf 1712335)) (node (lf 1007675) (lf 7453340374375221149722) (lf 1007675) (lf 1007675)) (lf 954868683447631936))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 1080992560946430010) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 7453367386077380771848) (lf 14564384981) (lf 14564384981)) (node (lf 3473723) (lf 1044953872617635888) (lf 3473723) (lf 3473723))) (node (node (lf 3288473613) (lf 85768618442780) (lf 3288473613) (lf 3288473613)) (node (lf 106115624206496) (lf 981902372551442504) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 7453367388276404027404) (lf 123710025179297) (lf 123710025179297)) (lf 3457383)) (node (node (lf 33537050976269) (lf 1080956277062434856) (lf 33537050976269) (lf 33537050976269)) (node (lf 99739700883462732043010058) (lf 8265123247394833252438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974447) (lf 7674593214670058078230) (lf 1974447) (lf 1974447)) (lf 954855489308098600)) (node (node (lf 1035923583082487942) (lf 8633995055385167888428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192777) (lf 127556637335622) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761)) (lf 1116998270033264704))) (node (node (node (lf 221195) (lf 136348770959460) (lf 221195) (lf 221195)) (node (lf 132504104607889) (lf 9150503900445091135552) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610379350219) (lf 1044957168468213768) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293511) (lf 8191291225207982391364) (lf 3293511) (lf 3293511))) (node (node (lf 14027071633) (lf 8855419025868775440412) (lf 14027071633) (lf 14027071633)) (node (lf 55531042054213) (lf 1080987063388209224) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459523) (lf 792716001010696212) (lf 7181459523) (lf 7181459523)) (lf 3473779)) (node (node (lf 6375612447) (lf 9150548923247225389096) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 9150639022727563657306) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145169) (lf 1044942875756363798) (lf 16175145169) (lf 16175145169)) (lf 864785695783780396)) (node (node (lf 1044931881915957384) (lf 9150666019036560490540) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898653840) (lf 720650709317615624) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178773) (lf 1044928583178731558) (lf 3178773) (lf 3178773)) (lf 126452897726536))) (node (node (node (lf 95118293082253) (lf 8855193845887406506012) (lf 95118293082253) (lf 95118293082253)) (node (lf 171531867521064) (lf 8855419045659984740416) (lf 171531867521064) (lf 171531867521064)) (node (lf 14832738461) (lf 5903633720499123699724) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 10805764233) (lf 9150359772062875484200) (lf 10805764233) (lf 10805764233)) (node (lf 47834058006599) (lf 9150539935839179931724) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 936836688792256532) (lf 136905372803241) (lf 136905372803241)) (lf 3473789)) (node (node (lf 14966579351) (lf 9150666016837537234984) (lf 14966579351) (lf 14966579351)) (node (lf 8707854109071898132676) (lf 765686711295754248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13651140118578578866258) (lf 7674566195271317061658) (lf 13651140118578578866258) (lf 13651140118578578866258)) (lf 9328721978)) (node (node (lf 26941055131661) (lf 6711476282) (lf 26941055131661) (lf 26941055131661)) (node (lf 14765695172) (lf 6272586614173472079880) (lf 14765695172) (lf 14765695172)) (node (lf 3490079) (lf 7674737338654227218470) (lf 3490079) (lf 3490079)) (lf 1117004866834595916))))))
set_option maxRecDepth 524288 in
private def p28471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc08f42a185423e6a322c05f01ce04c408f42a185421912799c4b306663cf2323c0c502623d9478d464584da3762312c5230b4d186e36a8624854317d4799826d183a36246dc81cb043e03140b18283055e00ec030861b03e2001402585bf0de61914150461b855e087c30d86f50c8e0a82799c26d1e653e760628f1a9e670344030821f0bea30746c4803b018a058c1418d0103960094073804b0b7e1bcc2f68619023e04bc79945f58bea3e6e1368de48beb3e0c13685f49f333e64099813118e53e66653813719f91886030828303e2188434e85d31d62000c03c4f5d843e3d727c8c52306fd3d7606482af048d3ac6030816305063d7408f45f5843e37646c4806102c60a0c07f8db901923e4465681ff026607bc310869d0ba617d47584f91855e03241418163043e033c7c881fb0b6e04bc7cbc5ef03153dd62588e068bdf018430486050d961bd430f85ef1ee93e4610f828301920abc0b1806103de186c37a8605031604c4680462b8c56186a7accf5903dd3ac603c8003023d13062608eb09f073e247c843c79f060e4425885d50de6180c33b818f04860f1a799c06100ca07bc0fd8f329f2b13241ee431f80920c7a7aec1f10be73d742f94f9381be0f627c5c1c51f153e466f88f8f84e2354a7c6c2ab1c213e2e0e48c2e9f1309b41378d3c8cdb19243364f878de617b202cc04300b13a960188ea49f0b05c405b41f780d207da53fca7f04f62d827c1c0cd072202622edc5db01313e0613e89f29eff0f847454f7d81c20e7405b4f7b83ba01627bcc6590b7d014e01d80528cd31bd4334465b80d2089405b435580d60d522f3c0990bce03e22ecc0990baa176437986e50b7e196c0268007060d0d6603583589eef011c11380b69e7b014c79e818e9eeb07c4006811e9ee7028c1344f71804601f27b7c38d00760b241948308878b19dc1e24f6d807603e2781c5d501311bee78181b88db71bec36d857e9ed73bfc0294f69855209a278ac56904c93c3604c8f0d031d16c600980991e2a16c27b3c69d0c41195e37286568cc3192433045d78bae026274fc09907863a7c2ea4f659e7a062a7b1c03b017601e40268f619e76173a7afc3e7090a1162761c0471d853d76365861e9eb707b47acc0790c421a742e94f5781a6083c1304f5580ca034c1078f329ea7069c2694f518846040420d4f4f85320af2761c22703751a3e37d868e8dd71bb437545dd8bba026233fc6fb0cfd192e30c8ec3048d18ee325863a857f068c15f4f4d833605527a5c2870b7b16f431d4f4987c63a2a7a3c39f016d3d1606785b69e8707b404c8f150c353d0637986189e7f0aa412546118dca184279ec6071e771b942e14f1b807e071c78d4f398e0a18ea79bc6f50b993a2e2bf85a31d161b62783c57f1e0e1ab279aceb709c51bf637e85a29e6700d40444f3180c200fc0d68f2903da183c797c6f50c353c860d182c08c2b00fc79445b780ca00bc04445af8c1a18542d785b70b7e197c7904f2d8bb20262790cf21009d3cae372865a9e5306b40dc4f2780623a8a792c079048e1734315c6f50c553c8e0358399016d179e2f386e50bb118be2db862e9e43001c18445e58de6179277fc0991dfe16fa78fc6cb0be53c760cd82c09e3700940254f198de6183278bc6f50bdd196637986589e2b1bd42eb4f1380c2086c15980c91e1d3c461c58f0f83160264786ceff0c0504a603381289e17062c07886051e131bd42f04f078e0a1b62782c5b70c291b0e37d86c29e07185404c85b70bb93c0612380990c523bfe37985d49dfb011c11881ba8da715542ddc5bb0da504b6033812c9df7069c1604ef988720efc7634ef7887a166277ac44b0b313bce1df84b49d2b161c2ca46f9822e05022dcc5b90df23a52778c5950b023bbe77186e89ddb06640aa45bd8b7a1bde37b85a29dd73b9425a4ee98b1a0c0c2074ee7896e3b963518ee38b721be42d1464b8b7a192a352c4b70b0a0f84352868107e53b860cc814e9dbf10fc76ec47d07f53b6e18982d29db311c42d34ed7888a166236ec6dd0afd1a0637686809dab13e42cb4ed38d2a1aac320468d8e0a1a32768c4591d9f15fc34886ed0db93b3633e86878e0a1a1a128c25f04a202da765c22d03e53b26291847106920dfa763c595096a0f7e37586ed0d490f561ea80a307bd3b162c2842907c20fc20fac069045a07d21a8c2d106a13b0e37986289d830e9c0bf841909513afe1938c4e8bd31b2c2f44ebd815202bc00f4ebb8b063ae62728eb78b461ac437686fc9d6b01241d083169d670eac05b4eb1873a3abe0ba84a88d331bcc34c4ead8a56169a755c4c1073a0f72754c0b103553a9e2cc850a9d4b010c06c81d700b13a8e02181db00b13a8606e82669d3f1bcc33b435180d60e841a84e9d87363a6e02482cd06313a661cd83dc9d2f010c1cd83189d2b16042d14e9388fe169a748c59d067a3a3e22b8e8d8b461a34745c7050ded07de11781f68a2b167419e85149d131ba4357c6fb0d5d3a1e2958b4788ee169a594c59d067a117258ecb1d165210ac5a34b1d885e10d458e4e858486156a741c59f05360a341424e818b3a12141f384569cef10b41db8e769cff39fc2178431149939fe524843914e539f613d827d123e10bc4914e7b94f62a2c2168a569cf3090c10145958b021652583c3b9077e2c1a73bc3030669) (q (ReplayFast.packedGroup 6 0xfc0808c53189217546284c498436018411a80b707160eac1d48c551892059425683271d3d16de06881ad043601840f682b10c3a0aa42f185b7025e052c078802d1e4a30fa2dbc03501a205cc0d58089011611dc781437f81a2178410d802f0b6e07ec7a2808d025e052c7bd80e701fe04140cd82711ad23e446ad8d6b03b60dfa6adc1ad007e01841ba8d5b005a0fbc07985df1e3216b430a82c3058a139c74b8d609f23090c7c88d6a86ff1bd41bf85230a4e25ea7c8c1db0c321bd47c889289f1b18346b34f7b81fe3ca61388ce48b6f034404c85e1035a086c0f6861d0bc616dc1388ecb01ce03c40168f2901fe1bd46ad4f2981fe35aa765c0ff19c916de0d6806105620aa401780d102e604bc2db45e19d9636e42f08f7b1e513e0e34684569ef7070c01882b30192056410d8f71195a04cc0c586051e6e3cbc0ff8079000a07b27b8c0cf00b13db6346848708ad17867658db90bc230741598f5f1a013d962df85c50b8e1944304862f031e0ed41254f639e76014a7afc159026200942e14f5d859a0bd22f0cecb1b7203242f08cad02660acc37fc1ff0436018437f800505613d6e7a285cd8b9a0232765cecb195a07fc6568d011eb300a405f85cf826e01e42e785e31e67039c0784f31872216a47034f2983963072792c5a71e3700d410a837d01193c0e10a85a69dc30344154819b048e07ec0444ecb8bc230740e585e1183a026468080c501ce009402585c11e123b2c09780f09d97171c317803501a205cc10d8089011607ec10a824705522d1c0d54ebf83da187479d804a9d6b0ddc2d34eb1826e1c0a73dc0df07ad39e633986de8e0b178c078470381ce1bca1e3c0cd078d1c0601d8f328563086c15846218446188237fc05d1e491bee01f86fa8b5f01042d746f384463ac2376c05d1ec51b9673f8e7a8dc701247bd46e182b63db236ec05d1ee11b561108f308d970ccc75f404f8076013a025c03b0095014601d8050809b00ec02645178b36145a289c59b0a2514462cd851088b7167422d44578b3a115a08fc05f023d01f602e807c83db01840f6412180be0482184c041061101e602e8078860f0104183430d80820c32185c0410615048e02f8122837300fc0dc40f9807a03e219fc063067d01ee02e807a8d8f0eec1b243f78b0a0fda1fac58507e90fce2c283f283e301840f842858b3e0a1222ec59d08b911662ce84588517167c14542898b3e0a22143c59f050d0fc62c283f08d830a4c73c44e58b061392270c58309c1138e2c184e28d7b1bb436e46b18dda1af2345c6ed0d15199637686648c631bb431846ab8dda1ac22d9c6e50b6518d637286348bc71b942f146518de63c0a2d6c6f30b5916d632885b48c9f194432746438ca2190a313c6510c4d17f632885fc82db1aac0b646a98d561aa234ac6ab0d291a1635586848ce71aac33946678d56199a2fdc6ab0bf50b2e36a82ca8d7f1b5436346b98daa1afa338c6d50ce11ace36a86b28bff1c142ff469f8e0a1b0234ec7050d711926324869e8cf7192433d46398d3a18e234dc6cb0d3518de36586368c131b2c30445a38e06168a36fc7010b451b6637f85a28aff1b8c2bf46538dc215fa300c6df0afd17fe36c857e8597194c165416d8bfe05b22dac60102d9004e2da80128b6716cc00945ad8b5a004a2e1c0c30076170a755c03b02b203140e380250262170a751c22d0a6207e274cc47d1dc119160ac86449c5316747af4e1580d23b2a37ac0391d45192e06d8e988c8f037c755409180ca0242046c065011906ee02381ba86a701ac1a9435780d60d5a0e0c047038106f602381bc837f011c0df41f980d207e20f9c06903e50c66024831881fb011407e408b80ca022a044c0650111023e032808e824f019c093412b80ce04aa18dc04906350c76024831c862f012418b462b85a23ad230cc0db1e4d178601780cf0bc118361bc85a68beb0aa42f6c235054d17867518e088b6f01942db808b1d0e06aa2eac2351e8d0a861c581ef846a02da04ccf83013237c47148d9f1c2a087402f81ad0542370406481ef197a07fc0e282b3056107be71482a11b82367c70a8bb51766175461c81ef1a110ac632581ec83df071c0648159035a017c10e803f01ce04c432380251e360ac42df86f30b5a17b4306801302423ca426d83e903dd17560328e29054237040648d9f02b238540d6805f043a033c0178d09056604c40c586090d96187c0f681fb0b6e02342e6c47f029d0a8670a81ad1b3e017c714821d1a120a8465e80bf03fe00a409b8f5a8543367c68480e71c2a06b402f8e29043a00fc5da8bb300ca034407f8c39018a071c0128f1b0b7e170437986f50b5a183430c85e100263ca40f684db0b1e07ec0fe8035011204bc10fc0f307ca3a2a0f7c58f1d1502662fa82a11f36087c04c81ef1b12301c64b8d971afa071c02e81ff035a07b43158f5c83df09b40f745c39eca012a0f7c05f043e376460e8db9195a0a0c0628133004607fc7ac409983de365c65a8d03026e376461381c7018a00fc0b1805f004a087c78d85bf0b82170c37986f50dca17542e6862d013201ec7c98f8d04953e4e1ad838b0aa20ecc7c98e1e83df087c03081ef19de36246038c97035a07fc0f6861d0dca170c7ce41ef843e058c141826d03dd3cf65f2813717ad07be0308cad1a0207fc073813703de) (ReplayFast.packedGroup 6 0x344032805f02ca0a8432885bf0096009468343c7804a012a0b6c17d008a1752066c0971bca38441108d9b013205b46de80cd038638ec01886191c6a01640678cb902660f1c065815900be00fc3288603031a09c42598d49020638da1e3c3910b5238e2066c09702da36f47088099019a032c71a86191c7503366f28d9b04e235246de815900be088401f8d0702620f1c0a680cd0062171a066c1031c6e028c06d80571c6a21d4259832d064e06347168e310c060b3432880cd062d171e02c81db1c750f1e0be804300ca033c110803f0542194430185f503150ed679b8604856300c402c416d812e379413880ff1a9103361c783911c62106471c40978bc2025c6cb8099019a36ec0b682b1184d0dde01181330b850ac61598eab1a0505b66dd8d9702da365c6dd80c905660564099818b0c0e178c0998d0300523cca10fc5bd050905b665a80cf00ca087415982711a8605f402181590192017c01f8d030262062c10f8602819b178404b816d018a0334613416d8bc2025c6cb816d056232d40e28c270046012c2e08f091a06039c09b80f08563025c2f08d9702da309c1388d43008a02640b9806501a20ac40b283751c450b2e165860086eb08d475942b181a2019410e82711a8601140b9805f007e340c7ce85bf043f0a8432841ef9e1203c20b6c5e1012e033613880ff1a85025e2f081ad043a025c0ff81ed0c3a3cec05f806d00c203340e282b1056609c46be8d2d0daa03fc60340cd8bc206b410e809703fe07b430f8609017e03340ac81330566062a04bc5e1043e325c04c809702da057c2d48db082db03240e282b3006a06b403082b103f605b46038cef0192087401f80251f3a170c2df85c50b8e04bc32886090c5e02240c7824b01aa0ed46d6416d838a06b4064806105660ac40fd8065007e010c0678f45025e3c4c1c582711a5a05f40f74097843e325c6be85e1013209cc603803506ea025c04980d1035a087414c8cef1f3a16fc2e48f410cf607b40f8827103f607f4696828701120234320835b02da0ddc6d681011b5e0ccc25683c286eb0dd40628273180d0dd667780d102e60194030821d007e09cc6038f9d0b7e19441c582711a5a01140f7427384e203fc696421f8bc20264066821f18a605f40c1823505820a9a10fc0cd0bc202642e68273038e056406481ad00c2087401f82b304e23aac1588ce503f6011401a837501aa34643808d1b043e34747b2860c843f06b406480610562087401f83c70962087c0c7437585660194044808d025e3c4c2e1860b004e0dd46864273819207141598035035a018415881fb02b2087401f827117ea01140be8d13025e022404880d506b631441e382729a27019401f8f13071608d405b85a901aa31541c88c508b9b033c2f081c50b9917866c485e11bb12e2e012815900be3d7c1548b8b199b02841534b8b818e088401f804b0b7e0a9c32880ad1715312615482a68c1b02e405180530c1a0ca468982cd08260c5a1d9c2cd05e1087e05c803f04360184301821f076619425cfc33300a52e2e1c882a1030238e21e2c65107892e26321857e8b9b03342f081ad030600bc5c481fb0b992e26064806105660ac2305c38b1a320e4468e818103dd0dfe1c882738b52315210fc09f0142086c305862f1e7e0a9a066c5e1038a17840d6821b019a03141bf821f04e6329a36ac0c51f3a012c0118c7284e707fc0118ebe843f0dfc06680c50bc206b401f821b00c209c436a81fd03fe2e245c58c7301ce00947ce85bf0b823cec78c8f410b5a3c2430a81f109b609cc10f84e705860e2c1828319198d087e7968113043d0c7e27382c307160c141c88cc7199a106418f46d5835a086c36a81ed09ce187479d8c48973b106407e45f3823e17cc0f8437f86fe033401a8b9f173a03142f081ad007e086c030809919fa039c7ce80250b7e170478c8f410b5a3c2430a81ed03e2136c2c781fb03fa358410f45cd8b9a02226b0c12f0226022432880d51ab7374469ac3910c1f16a46e9437f819a178404c803501a203140d6821b1a6a183c7828f2f0b8e07b47ce80530c1a07ec046827106ea339468c810106fd34d601a8173018a086c30a84e704e231242e3862f1dc217b2624cf9d189204046724c49818a3e74029860d1a360ccc1958d191d3a344a306c0c51f3a012c0138d0c86ff0ccc68d40cd8bc20dfc05f80cd194e2f5c10ac0ff18a503361bf80cd042a304c6e886191ba90dde0a5860c842b02641bb80cd18a205cc05c8215033617b210ac0350112022c10a8eb486ef00bc06680b90bc203fc2d983770296169c10a85d386f202321bbc0ff0b6600bc045837704e23e322d9c2711acd0dfe2f081ad04360dfc6248ca703fe07b47b385d3194e3e642d98cfc989306b410d8c4917ae07fc0f68f670ba62f5c79e85b317c9193e32785a2989303fc62981ff1891314e1388c88989306b410d81ed1ece174c1388ce5191200a409b80788b6700a403c437f8bc202641bf8c13005e033c7ad8cfd035a039c01780cf007e086c03081fb042a07b430e8f670bc631242d9808b025e03c46ea802d0dea37122d9c0e7019e010c03282a10bba05940b08dd31a6a169c23b847106f63b046e28dcb005a0b142d94c4982fa16de1388d3486ff178404c837f17ca00d406880e704e22fd42db81fb011a0d6c022817300ca))) (q (q (ReplayFast.packedGroup 6 0x36001811f0392000c08f8221035a018401f8097001a058c0a58cbd0046012c2df85c11e823cdc78481f10226046403d85ad1a120d6c16180f307d60b5c2e38e428297058c5da8bb3044206b4030803f046e01b468480e7004a012c2df85c11e323d042d68f090c2a07c40f684db0b1e0a0408980f307ca17fc311820881d7052c2d3400d823e000c11081ad00c200fc006817103e2167c1418bb3197a008c02585bf0b823c643288f371e1218542c78d091f0e03aa0b8c22100c200fc30e8f2f1e7618442eb804b00a618541c5802700460c042738cbf1d36331a006c097023e000c0c6800d02e23704165cd0903df039c0128131009607bc2e042018a46147a0b8c065008a0884030803f02e23424012804b0b7e19441c586e0831b1c1461740eb81ce04dc2d6812100f603cc26d830507d20b5c165400d844206b41388d53050630bc0f8812f0c3a3cec025802301d5000e08f8097000600347528c06801b08a4006809f01b2034c06e80e117ae304c6288133189205641108061007e062c301837f0ca100361148221035a018401f8ea504e22fd4022817d0ad2304c0ac800d0386315c0c68bd702661c043028f2f0a6506360328f571eaa02dc154812f1e2100367528569182605641388bf502fa0114114800d17ae04cc0c6820103b2315a006c159044206b4030803f00ca063405b800d06e915a6752827117ea05f42f2453383da07ec37643b1802e0162100c14d0e1906361108061007e02dc1c582a705523c3a075cf55191100360fd838b1e85000e08f8221035a018401f809701d6036406980dd01c2301c61c8c1317ae0ebc6288283026617bc2f981f1001a06340018f2f0b96175c1d8807a81d7047c075812384da367a075c11f044206b4030803f012e14cc2b483af0c8a3a945c08b831872304c14186f30c4217bc0f880eb0402063430f8f2f1e3e175c37b8f6d024519160368f988ad306b42b48c391d622f922b4c5690c892e9611586ed8ac209922b4c1ad1d6215a22f0c06d026e3cf4684856984ea3b2a299c11f044206b4030803f012e17842b483af0a6630e45eb8c13050609d403285ef03e22fd40c6861f1e5e011478f85d702460e2c2438c5502fe1b8611580b68a671b8465e8533194d1b8608f80970dda00bc37080588ddb06b437980e70a6633f2370c1dd1c9d191607f8f8e8bc3047c2b485db84da37040988d088ad315a408f8221035a018401f85db18722f5c141816300ca07c479785d704ea0e2c5fa85df808a3e122edc11f01fe3e247c745698456025a1d7c16302b237021bac12f1e8a304c0988be4854309b461c411f812e2e946c48ba71bb218bc60e8375195a008c05d85df045217846728db902b20ebc2b482a10146038470285db009a1bb42df85c50402078c7c38609023e048c0c680eb09623a3a2edc32f065238246fc8dfd059a13bc18c42a182b202ec0118ba7174a0a842df85c10b8a3e1c79b860900f206340fd820103c6099c08f81230dee158c075868d1c0a12c422b4569812e36243178c1d06ea32b42ef8ce51b7205642f080bb004600ec02f856901c238142ed804d0b7e17042e286511e6e182403d83b10319176e05d802300760cbc1948df91bfa00e416686e105e6172c1ad807a8ad3376404b8d890c5e30741ba8cad0bbe178405d8ce51b720564011803b00be15a42df85c10b8a194479b8609071601ec0c6835b09560ec41eb8e048ad30ebc11480bb00460a821d7c1590bc202ec011803b00be0aa40c586070c0a182479d8f371e2e3824026807900f60ebc2ed81e30c8a34021d7c35b07160ebc70280e10ad20f62672c0970daa177a5c5c5670b4d0a8602581c305411b8602f8f310ca11b560b985e5856e08a415345df8c5e30741ba8cad004637646c48df10bca177c68045e586ea362465685e1826e34021bac09701a60dd40e185e504523d5401a85e08bcb36246ec86d51b7237c45c5862f183a030c29945df81ce00342ef80f086eb025c06980650c5e30746c48dd90daa36e40618705185e37c41148375004a34021bac0c302b2170c02582a90b7e17142f28f870c1206341ba8d3d01d21b8409084851c0e06041534375808a05f40b683751eea381265cc47b0b4d30be00685bf0096000c00286f2801b0a0c1118f871e8230bc00681f08dab025c3178dd91b122e2c36a8df101330adc11480d31eaa00d410780988dab307468080e7004a1b52617c28302c6047a5c5c0970e0b04bc7aa47018ac23da40c5453384460a0c15685328dab0a0c0b1811f0e0a17c233dc2110a3d18be75280968c1b08a40c08f7c8c1700bc11480d903ae17d67aa85e1841e099404685d58a4e3a4a2e6c18106e914ce0ac8f96854309a42b08e08819b14cc05b4099811a099c0a585270b4d025e04b8d9b00be38446f28221007e02640668c2f1f1609c46a4817d054236f40ac80c30b9a32e401181330096170c2df85c10b8a0aa43288f370c120a9c1c5807b031a02841ad84ab07620f5c71a45cd82fa01942ea80d50b9a38d22eac0650baa05b471a45d582fa17365c58d06854338441388d49054202e406380bb1c6a32e4032816c854306b402f803f054232e4011804b0b7e170479b8f091a0e039c09b85ad01e601ec16183eb06b60b5c71685c780720bc2150c17d008a088401f806501a20a841ba8e388543) (ReplayFast.packedGroup 6 0x1dee3c8871118aa0194033814d03361dec2cc827b0f2d31560328067020205323c8c0a501fa01ac0338c551dae1e5c2c58791084a1054221843f020211ac3c2878907c633f43c5877f0152026c03280670f260f741df85950dd21bc433f86a907e612ec65ac13b026232623c8c0a501fa315476b8797197633943c8875b0582094c65a47919dae1e5c2c0806b052e34043c987910f1603ac24b878909a216741d68ccf8db22e3616085bb0aaf08dc2ab47919dae1e5c68082c10f260a5c2c08065046e333c66887910f0601dc1dd8b8d0c391e4614b858b0b0201ac03283850a4633bc3c8859b0769334625580a901360f722edc5db0df9333e11b84ab0f260a5c2c080650b52340c684878300ee0eec6688ca9095e333a684c5a50b0201ac032847b08e20e0c3c2878905aa10d41f1859d1a0f18441f84d038f2602a404d83ad07b6155c23886cf0f1216747714d019dae1e5c67ec27d0ba61cda672c0a501fa315476b8797034e1e2c6728cef88721dfa672c58b04fa1cdc3c781af0eb6332e14b8cc78b0216543748cbd8d5e3b8c2bc84e29977029407e8c551dae1e5c2c5858119760aec15e8253034e1d6c3c582970f1e076465e8785086a2f1c1da4cbd8c1e0ff43c482d517c932ee05280fd1dae1e5c65ac27d0e6d32b6674813b1921329e098813318d9315605280fd18aa3b5c3cb4c5584f61dea629c1cd0369312601b808c928725444a182dd1261087e0f3821e987307440df4c3388e21192617c063072a1942613c4ad0919308e0bc8126983b05cc05b4c1381ba05d405b4c0787520c725facbf5186607246f54bf5838a072c6114be58b3a3aea210c04508412ed626b84e09767162c2ca47f997661f0c16f87f897670b8416d87d8974f0d7c1ae8c6e831b06341834421809210825ccc0df01a231d25cbc4f503812e0e034822d016d2e0623981528bcf00f42f3470582ee03f2381c413074e0c72310c3a10c4109ae069808c84c709ac05082628c3f11fc043815489a7134c160460d834e11d430f44d38c1a134a380c89b052a2792379c4270d491bb626a84e28dc30f8421383f28c8b066c23c861e8c5f11d42d346238a42169a310c2d10631187e26984cd0582183415e42f989c21aac36242ef85de006417c461d8db216ec2ad46118d0a1b7a307c46f07f5182e33f86af0c0b13842be83f08beb1a041f845f38db21afc28b45ef83460af22f2c4710692118a2f0c6a30969176e34083f28ba7097416045cb8bfa168a2e3c2d509c116de34f86f68ad310d41f882d502aa0e240c183ad097514ce23685a6893b14fc29e80b703260f4c26741a18a7e02da0c9c1a1032602da1f4c2350a9d0f9612b82c0876b3bbc2ca43af8ce21a4a1bfc6eb0d890dde12982ba86eb0eec1b3431f8312050a182c4d70a2d0c0629285a685970f8c22e42a188e211a2139c4eb0d72180203cc18b076a01e2130c0370115085606380bb018a32ea0f8c3091ef2013a0f7c47902a907b60138325061206367bc804c82e300bc045416d8456158c1cf854e82c71274231415782ee049a091c52b070d047e0ec8f1481e3036401980f081d711b4247846280fb03f420a810e80570304015836300f90266201848c812f11f42d340958452099a049c497099500861b985a68007025c00180b9004218bc61380c3018e02ec6dd8e1f02c632d2010c003023e025c01080c3012635f436a81228127000c01080bb0186047c04b8093194e09b436a8cbc8127000c010811f012e024c03280c7018602e404c8dd102da16da049c0030042030c08f81ad0126025404b80eb1b8233f414180e70e0a17ca075c0030042031c08f809702ae00d405c80ea82c700d4075c16301d63d520abc26d1c950086001811f012e00846038157192e02f41398d7c82af09b43058d9e8043000c08f809702ae00820b1c2130ba5055e11481571d4a2f5c05e82cb1825055e05c80650c16026460980cb18a209c40b68bf481e3077402c4021823e06b404b80211d4a30e43818be4804304bc15085db0bc23d5410a4003823e025c00180211a0607246cb80e7004a012c2e08f0901e204bc09b8f551969008600180971d4a309a006c3a90631000e08f8097000600340108157192e07240118b99172e0a6411081ad009616fc7a081f103da0a3c7a541578042058c0ab80d300ca08a415382b704e235f4696815f02960eac6d8416381a6019411481630c0602647aa8d7d025e062c1548f5703b236ca0b1c22100c200fc328838b04e2052c6964021804205940ac860f0042055c2f240218392008411486d5031a027c07081ef02c606b4110817103e2018401f804b0b7e171478c8651054e182430a82a91ab60ddc0c58ccb022a0c7c2d641ef98a616dc6248376831b08a40d6822102e207b40fd818d0b7e09840be803f00c2194415382a903de0ddc69a8dd10602158c132430183b237520f7cca703de31ca130c1fb18a616dc1bb82a904c207641388d6a85970adc0b982a6831b012c0b1c023004a31ca010c6d5039208a403280d3044200fc03080210b7e19441c5814b0b6e07bc794414b808a05f405b40218392034c114804b0042009c2fa80d31eaa083c0ec808d08fe3c9472d400d801a048c08f4119892e16aa006c003023e025c00680d301ba04646e081c9059504661d78221035a0a0c0f881c902e1)) (q (ReplayFast.packedGroup 6 0x1cfc38988710f361ddc3d181e710da13d4291885f070a160c1d687b78db216ec2a944f590e2213c054809b00ca019c40083db09e91e8e2cf806900ce0a2c5c985bc8f3721c442780a9013601ac033830110da169c295880107b60cf41dd8dac8e27029c03280690a6e14c40e0886910da136438987510eee1d7e29482168ea3079c14585130e871afc31f471380d2019c12e82570e251cfe05280fd00e616643bd8299055e088c3c8870d022e029c034806705761d0c39f853704ba070443487138eb21c4c0db8d848e7f01cc05280fd0b321dec14c82bb046e1e4438682910b3e1cfa3a1c0a505320aec11b807301fa1dec3c8870d0522167c6ad873f90e2217c2c186d28e27029c04d877704ca079c298886c8e1b3b5c39842af814a329c07e42239dae20fa039c7910ef6167c05280fd0b021cfc11182990e1a0a44389874300e60a0c08b82af194e04642d587a3082a0aec65082370db2340c30d847b040a01dc3fa42af994e1daa039c0a501fa1c3414c80a7013601940348067023216ac20a807304ce06ac3a8847b19a236746cc8c9b1b0207fc157875e8ea332ec054809b00ca019c1ed879b05361edc3af84f587760a7603b8c9880e7029407e82990b56105420c8119014e026c15d823704ca0af407f81c3052216942cf806b00ca016c0348067053a0a7c27a87af0ea2365c6478bff1b2a01cc037803b1816012a3a8c2910b3e01ac034875110c6147c4354d6b8db235a635984e090c71604369c6d30db11ebe2c087730eda10d43b3847b0c3a0eec3b2475183ce34123a1c7130ef6029407e87910e7e088c38682990b4a1ebc15d825d0ac6158405380a501fa14dc0e08ca700d21d4414181170e8635ac41a4751814e14dc0e085311ad2218c033856b04ba1d440db8d909ad30a7c14e80a7014a03f414c8537038216ac20a811900d2019c15e80ff09ea34140f3826d1b0934163b6885788721d8a3d7c7130ef6029407e87910e7e088c38682910b02167c29b853105361ecc3d785b70ebd1cb635f85128e27019439f85a500d2085c3898d5b014a03f43bd879104461c3414c809b194e04642d585310f4606ac20a85630ac2045c396829b0f651cb665d872d00ce0cf43cd847b19a236da3cdc29b0f351cb603580671b5e35f42598dac8e271dec05280fd0f221cfc111870d052216042cf86d90d6616ec38985a500d2019410b82370aaa215c435872789ae138a389c73f0b4a01a4032821700d619ea386c2990b4a0194034829b0e2604642d5872309061c342c585810e4e1cb477c87168e4f0a3c2cf85370a621c9c39485b789b2079c2db851284471cfc3c8877b044634146b44d6b836e377a6b4c5a50b0201940348d690e1b1c3c10b825304fa1c326b4c06b00d2087c6b3c51f0e51356e2d2806500d2095c10b421f8b3e0a3c10f4d05814a03f43bd873f0446329c2d28d051ab60a442c0859f00d601a42d1821f0c860a1c28f8d61822e20e26adcca7052216042cf85a30c860a1c08b876b04a609f43a14d05814a03f465385a500d601a428f80650b4a01a410b82910b02167c6828d539a3a1daa682c2910b02167c68e85810b3e087c41c4ca780d6019c6534cfd8b3e087a399c27d0e65088e3c88cfd014a029c153873f0f221dec07e806b00ce088c3d18ca7893e11aa3d3c06500ce1d1e3d387468447029407e8117194e110c23a8222994f01940338c91014a026c0d58d77027633a239fc0a501fa1cfc65380a7054e33ce20a85aa994f1cfc21287910ef6329c6ad4cb7853216aa653c77b0e7e329c080859f0522045c15e8299050e190c2c085a2994f1cfc2128cef0f221dec38f82910b16329a39fc0a501fa33bc3c8877b07f61cfc38f858b05221e8c6568d03194f331c4194ca180ca01a41418cb7026e34123d3cca719ee04dc650473f814a0fec3c8877b014e1cfc1538223814a03f4111827b02321e9a111ccfd00d2019c08b8d3d1b32368407f8223053e13d239fc0a501fa1cfc656c1a71a251d1e6568d768e7f1e443bd8d5307f6358408b82910306167c39f880d0e8e160442186df1d7617ec1f781408e8f01ac032806900ce326c6cc827d0e8e06bc3b681e700ee212410087f68e7f045c14885810b3e3d2c07f83fb053a0a7c27a84350e7d302e1c98efe8e7f0a6400b806704fa09b439f82bb0b4e08440ec8c531b2113d6053806b00ca016c0338cf31b5e326c605827d04da00a401d80bb009636342df81c10ca20e4c27a8da89ac31c8c38d84351ab7162c13e870d035e1c94387828f198d34f603280671a7a33ca6a9c10f1a933a941604d3d9b0204ec64d4d2d8b02167c21a8d2d0e3534d632182869a5b0a4468ec1171e95346e37485949a27125c2664d0d87ba0e123d1c27b0f4533f613d871299df01ac033846898ab008c0268f610db91e463bd80a501fa31543c88cfd19de0294053806500ce0a9c684c19b0299340e4048435105d33be6778d0183360af267ec06500ce16940a94cef80d63b7c03480670b4e339423f84730a3e09ec3d3879b0f461ecc19e8e211c9a0a0c6d747a78f3e10d43d34ce580ca019c23c819d02a1334665d843505361e7a65dc29b0f4d1e460528c5501fa3b7c3bd806500ce1e440cd81530b4a166440d87bf0b0a0a6c146859f00d601a413c8759035e1ddc28f821f10d91e4603280670299) (ReplayFast.packedGroup 6 0x18943fb43bd8b3e203414785811092210c36f867300ee0b845c9836b0a42212c1dc87d485ef18141da806f0e26143c38f828f0b02167c032806705ee204c31887f100ee168c3218725022e0abc40442f78c0a0a3c2cf82f70b16160477186e90b2a10dc3f142f78c0a0ed4389850f0e3e162c14785810b3e18c45c985211dc61ba417b8595086e1f1217bc581051e167c2d18643003a005c31882f700de019403380770e4a045c15783bc8e53069c15e472598fa09bc14343bd80ee0a3c2c0859f1dc61ba436f867300d601a4037806500b6019c41d883305c22ecc6598c8506d632fc649842b03c603a41c683bd0226179a318c06b00ca007400b86308e3f01ac032801d002e1c8c38d87af0e321c7c39486318a4618c238fc58b051e16042cf82af0e3e0f8c74584d70e491ebe147859f0e4a0b8475d450f80de18141da87130b0201ac0348bff08da11dc60581e70a1e1c7c38c833d172e350a287c58103ce0a3c2cf821f0b461e8c14c86270f5e143a605c605076a01bc3898bff08ee11b42d28c0b00d601a46b34c0b851e16042cf806500ce2e4c3fd827700ee31f42d1826f1a69300e17084e0980331f41388c8c97ff169403580690e462ffc238882f022e300428f884898030a3c1f74bff8e461604037806500d21fdc03b8b951092079c6418b9784de087a5cac5a5172701ac034851e906b194c3b1c68507e10ed6302806500ce1d8c1da88350c0a1d8c2c5828f0b02167c77186e90b2a10e438b43b58e260ed438d4b8780ca019c41ac47d0ee3066c0a847638ec604bc2558605051e16042cf87711dc61ba441a8bb3085e20146538d03022e2e4c69648358c0a1604147859f1dc61ba42d1864301ea20d41438117176610e43e8483581ea01bc3028763170e1604147859f0ee23b8c37486f70d3a162c5ca8117172e10fc20f82fb0a8220d4274c4d509d12e5607a806f0c0a1d8c5c38581051e167c3b886fd0d562e542a086ed10692e5e40e842f0b292e5630287630ee22e4e14c8605051e16042cf86fd0d561bdc34685ab090611642be84e2970f1604147859f0ee21bdc34685a30c8604bc0538067170e03d45c9883904ee38a41438827087e107c5cb826d04de34925c9c28f0b3e1bdc34f81e71723135c2894b87851e167c2d1862700d6019c40981e7043e1e8c14c811710120a843f887af857601dc11b82048ee31dc4147881110a603d40f38833022e1e8a3b8c06b003a005c03488110a3e169429182f307fd1d8e30283b58b160ed2399c28f1de118fe147859f0b7a18fa1dac435051e16042cf83b48c7f0a3c0f3821f051609bc641813719b9181631f87670e261c3c3d7876d0b3e0a4421a86050eca1ccc2c087710dbe1a141f882df0ec518162c086df0dfa1a14355877105c21812431c2e10ee1215e0358067026212dc241846a8f5f1c4c38782910b02167c0d382bd05321ebc2368d528f5f0a442cf82af1aa51dee23682ae8e6701ac03383e305421daa389c06500ce342231fc06f0e6618fc03280670e26054c387471381ea1dac08b863f0e261a5c3bd8d05084a1e460d3810a8ef71dec3b68449034e34f23bdc0f50ed638a43b48759887e0fea389c0f50ed6045c14880a9014a019c321828705321c4c3ac8449087e1db43b484a9090a09bc699475980ce09bc698471390ae1db408c876908621d8a31fc0f50ed616042cf847d08ea1c3c3b68291022e168c37b86df0c861a3435482871c520a643b482bd057610fc20e8183046e097424187af096d18c617a838680e701cc098813718fd17ee032806904ae1d7a111c06500ce088a21dc47508760fea2b6c13b1a45143e38c81170fe90fbe0f387a2855f01ac033849308cd09de6b08728844711e40d1815082870cf422b414187c60fca07ac06b00ce11bc234407399ae31840998cd880df02943bd879100e6088c07e8ca70b3e3b5c398883f0522045c143864300de15b42d1406f8ef6088c3c88073014a03f41578ed70e620a44653883f022e0a1c32085fb0c7e186c31e86ab00d60194034806700de325c0a18c8f03060b0411b82090eee19ec436850f09c6217a037c77b00e6029407e82af1dae03d411187910e620a443898ca7107e045c143863d0c6209dc32085fb10c6050401480a501fa3b5c154806707de1d6413f81af0c6e1ddc2e2806f00962e1c15b81d717f52e1e0348067058203fc60081ff17fd0fbe05280fd1dae019c0e281c907de0b0407f8c0087df019c15b8bfb1b06040c0788d8107fa35e41f7881a90c71dec03980a501fa0abc76b80f504461e443988291194e20fc08b82870c7a18c413b82a900ce060c09d80bd0582218c0e48d4917b9218e033875904fe075c31b8bdd0b8a1e9e011804a8e27029407e8ed70e620a4438982870c7a1904318869500ce0aa405280fd01ea1e9c67480ff1806218c13b8577194e16ac41f848308b1218e0328067192202ec014879b8392012c39fc5c50c6e09fa389c0a50e7e03f2157c22300e61e443bd80a501fa029c1538ed70e620abc39882910e26190c143873f822e329c41f47138522167c2d142af80ca019c5c38b95026e2e42111c0730ef6029407e82231dae0aba386c06500ce35cc673813b19190abe14d87be84470a6405280fd19e61dec05280fd00e60abc11187910e1a045c14882990b3e01ac03285990232)))) (q (q (ReplayFast.packedGroup 6 0x29c2a740718d561b4202dc6ab09c5004e00180a7035e06ec39b80131dea09f43cb4013800617ec3c9878f0e261c4403780a90136019400e80170f0a09f43cb83bd0f161dfc17a83dd077e0b7c6878bbb07b604fc75d400380061d6c00987970b161e3c038878500b61c4c665871080e303d43c4859d0e261c4414b8cc71d76109416a83fc80b710dc3bf40138006005c0f183bd0026165c03a875b00b61e4c3c580a901360194034877f07ba0efc1388ddb195e07fc0ec8de680b7005c0da40138b32000c0098ed70f0d004e389844b00060ef4388840303c6164c3ad806f015200743c2831700ca01a403881050026336c6308cdd04da07fc67082b719bd004e201878b0e0e0aa405480a500d6019402d806900ce03bc076801300ee04dc3c182a10f1212a424282768027320c6408bcb190e32240d681c90592004c31c827e80e3019403380730ad9000e00183bd0006088c17b87770e6201c423b83ef055e20fa1f7c777051e088c398811705fa0fbc43642fd88ee1892038c06f014e0194033880100ee01c40f3886d0ef620fc08b8c010a820702038c06500d2019c64781170ef620fa001c2f700de01ac03480030eee01c407a883f05fa200427a886d03ce0cf46a18bab172d13d617b800300e20bf407a883f0eee019403384f50bea1cc227ac1170a6213d217ec47b05fa189443642fd8eee079c23d80f5107e0a3c03280670f46045c0a9873080e30bdc001877700de206c2c280710c0a1c344368871109e02a404d83dd00d20bf41df87ec8e37163c387c4d91d151c3603580690401181617b800300e2213c40d87770fda10cc293806b00d21c3434186bf0c0a147c436460583ce1814289470d8e1a0fc416f885e8e1b01ac03383e3054220fa038c2f700061ddc03780708c0b136429b886885fb079c10f826f1a8901c6400881b109e02a4053809b00ca007400b80690fda0bc41eb83b705b601c470b8cc1037607fc0e68e2e80073b5c0014071876e0b6c6fd82711ab9000e038800305fa2e1c2cf87691042201414786050d2f10942cc46058b0a01940338ee70306053217ec00300e2078c037860501ea3bdc17e871c8c0b01c43028ed70e391816001807103c601bc3028ed705fb02a40528067103a12a417e460583c601bc032801d002e3b5c3b488050b2e1f342d987f300ee0b6c17883da8b6711c430243db990a09c4655400380e202a404d806b00ca007400b80670906000c07a8ed708ce1a5c3b488210e3a201423882f107ae1fcc3e6807705b60edc660400380e201bc1ed871b0b663b5c001456d80ce0194600870d04e215b466b400383c61664035806700d2000c22a844b00ca30042cb801d002e1da438e882700ee1fcc17a85230e1e0e0a38dc5b30e363b5c3b4471b83c601a403381e71dae1c7408b8d8504e2349a2d9ced710390f6e0f1806f0152026c034871b08fe1c7c39183db0e4a16cc3b5882f10761fd40f383bb1a8a09c46ed45b38152026c1ed806b0ece1db43b9876507760cf42d98e048ecf01ac03481e70ece350c1388dd88ecf079c14784550f451c96054809b07b601ac0348067109220e4001886b0ff611541dd8d2f04e2362a391c5970ac23c7238fcb950e37019403387708e3313542c18e8a80e31c4c038469780d6019c23984668c7f019403385f588fa054a0f1c6970b2d01c62cc844b0b2e1a5c20180a9014a078c254806f00ce01c438d880d1012121417ec11704ef34cc1388d8e80e301bc0f1863f051e165c34b8599084a100c05480a5095201ac03283e104ee01c4391882f022e0bf42d5860505321c3c2d28287070618f416a85f480e31614147859f090a1f44038883b077e1eda038c70f00d6019400e80170aa2157417a838300e11c3e054809b0dc3157c1ee427780de029c04d806500d2019c370870f04e2363c6ee81e703fe09dc6f4853103b20992387c09b00d2351c0ff8d4d03b22e92370cc8b04e232c234bc0a7037613f40e0463f880602a405284a900ce1db438787670ed60a4408b83e3090a1164699826f1a6a1a5a0f1c06b00ce078c234461b87763baa302c0a9013601ac032801d002e0bd41c083870aca0f7217ec7d50b0a0a3c2cf87f705b6341a0f1c0f500ca007400b80690b4a11c417886050faa1db4391880d0fee0b6c03b8b931966079c4244071802e01c403a87fc80e3100c054809b00ca016c00e801700d2019c18b83d705e201c43f4807589fe06d2038c2db076e368c6ae8e171ca633040b080e9007a078c0f282fd05fe01d403885b08c0b11c42cc842501ea167c302870f0ece1d94148858507c21b7c342886307e118162cc84250c3611c414785a501ea167c03580690fe2161436f86850dc2147c302461b80ce01ac2358483051e166407a859f0c3618fc2c188108c7f109436f86a9096a0edc3e4461b8b3210942c283e10dbe1a141f886df0d521b6430d806b00ce11ac2418ee7096a060c1b182c1046e0822302c59f051e161423886df0d521c643fd81e710ae1e8a287c4470b310ef62268598876b11042cc42f78c0a0ed4037871305ee143c07a85810c7e0ef4417463f851e167c00b8067022e168c3218287053209b413782bb18a63492287c06f0e460ef6224879085ef18141da806f0e26143c38f82f70b020194034863e85ef18141da87130a1e1c7c17b8849077a) (q (ReplayFast.packedGroup 6 0x33862c28d0699bf0f34267425184a20b0266ec189063e07fc15a4cdb806a024266cc59709f22b8a66bc4ff0b2d33461708cbf89ae166c6b5436980ee0da265dc035011513d61db84f48c2310ac21b8ac687ef18441fb4cb387c2176a658cb69084e2d3a657c189076e20ba656c2e10f1d0e8616883a106a532ae2cd84d71e691c762cd84d70e39329613d8ae89943121477343df896e0f7c2ca4c9b84f62a0a64cc6c5192f1aac5da4c95887210c45a24c919da60a2a2f0c68f0bc1323613d8a909727064405b456988fe1ba4378867f0d5215a22b8c6850d6915be5c9856f0ae2145c645c69308b92e4e37b85f30d1a2e4a644c435086e2b72642c435086e2b7a641c0df07b93206221841a86ff0dfc13b4c7f875a154a63ec4d51ad5317e1df882e98a71b0c628c6cf0aa5309e0ca82bc984310bc21c8aae982b09f44a84c1185be182c374496d96da09f44b6492984fa24a2350c68d0d41193e32782b4981f1af4362851698170b7c7624c018866109c56345f38b3617ca5ffc189105d0dfe1bf8e9480b7016c3624bfd886610d45744bfb886610d45794bcf8b062f3a5fcc42d16352fde12b82ba97c333d41558cf697bf062454d4bdd886610d42138aca979f166c26b85f280fb05fc03e45b381ea16ca27ac2dd09e91d461478750904b0e4461346ff817e1bfa407c3ad10491be614886f881e7039c07948099012203a5e6c4431959047e070811e858f0e34163463188ee18c2371c0d90dc51b7605d86dc887b10f43c54bab805e3dc25cbce1d1c2e0c946144b9586a60b3c1ff4b938afa11725c3c22f016d21c61dd84b48e1b068c38645d989fa165a0c6c227037d00062ec8001001606320e6c1cd1d8516be1d2822f0a3a153a008c0110b5d21b624f841a90cb127c23247018e020a3414888ac90c70b845da485788ea0fea412c3291049201606c82688d971ebc62d86cb18b91ebe40287ae90ab0b8416f892e82e3033c0b842c7858e0d7419f484f89de0032425c0c3009520fe01280c5009520ee23f8154903b011440e83250652357241cc47b07fd20ce1f183f0905f3b9425d44c38986169a413c15b0192179a03cc0bd00f1209672b832f1cd117c6238838481e700a409b80f28bc7178c2f842f18036005423a82f09043303c60a832118212076022804317e220561908bf69023079c741480f9cae0cc47354809864a0cac731480586560ca473947fb835a1bea30ac2210c290bc623b82f08feb14a42d347f398a20d845ec47ef8ff21fbc16e880e8fe3370c1948dc68f5f39a41998e6a8bd317fc37340098cba3cac2f48f2d001203e23b4c47b07f51a963528d7b026e3292352c13b026232522b2c56517be2f240998bdc8acb15945e7813717f5159609d8131179907c60f885970b3210942b286a509fa13fc22584450ea60efc405881f10821da442247538036005417a8049008e011440a885510ca20a416f83031ab209c46fb474b8fe230f2352c599089607c42cb86a50b3215940248047003600543a582790f4a1e741df84450f6a1e8427c87ad05ea1ea418181b70f091d2e0f885970b3210942b287450e7a11143a987490e821d2c3b4c2df07c21da477441f18b32165c35284250f321f4c3f986b503e209e439d41f189fa1eba008c011000a07c23f9c04500861aa425b8183020d1a962cc844b0d491f3626a84e08f5f1f6437687de8f3708dc2aa46a58f36159400d80150d4a0bd43d746a58f361664212804500861f4c3e38445020e1f2c0c186a48f370aa42cc84250aca011402187cd020e060c0cd879b0fe61f4c3e387150b0a1df42cf82911dcd1fce2b28049008e0ca419787931bed1e6e01280c70b261e6a3f8c1c91bed1f362cc80ab008a010c3e68445020e066c38a81270fe202bc055809d008e010c00a8c2117fa12a409b8bd1011602242388f028fe30114021827104da2fe42d48bee8f9b011c02280430f261f345f8827118311f362b28049008e0114021832117e609c460d47af80921ebc194832f1a151ebe024804317c60c845f047a3905213fc27c87888ea713f427c87528f27006c00a82f48f230ca462f47538e760efc3a9478f87c20fc20f6c2c503d91e2e0248045083d1e263a081b7104915962b285988f0f02bc04e83d71db202bc04e83dd0a4e0f5a3b5c4730b4d1da676683f08acb11142cb87690b2e02bc05584a9013a1dac1ee83d70aca3b623c2c2df1bed1e0e60c81cb1bc11dde0248043038a072461647738bea17823b5c5a90ed51dc602480470086006c00a8dff183e0c9417a8dfa8ed7011c3b5826f0edb09c46f9476b808e011469f826d1aa91da602380450dc2382c1388d6c8dc302bc04e86e08ecf087437d45af8b5e06e23b2c47302a91d6e1628323060d1cde75e83188e4b039c09b81208bbb00f40b485dc82c711c41a181628e4706a41e784ce8e3f064c386471d8db21afc28846418c821a5422c46938d7e1a4a084c0450086069c08447138b3a045c768471185be2ed2386c479099d1c1e231862108451b1e16e84e08c0b132430745f5886615b616f860a87db15f41f684e087b70a5c1ed44f589aa13841b283ef8ce61ad21edc07705f31b64338836a85ef135c17c8510855f39e4363427789b214420f1c4490c1d04fe01b809080eb14142cb4073800617ec035806900e6149428f40738152) (ReplayFast.packedGroup 6 0x10f621e88451082108442687d3086216242ca86e90d5e15043938846887b10f4210884d0b1209c442084d509c61ab4359869d0dde13b42048e94887b1c846c58425087a108442685891eb61d14057809d17d609ec13687a51082321c671884509f61f4c1ee8595103a1ba416a8f4099c70c0c3e94c879eb61d1402380450086077c15b8d5697d7011402181068f0b10842ca884c8e4310844268045008609ec3d281071eb61d14055809d0092011400a819b19c61c8409381af1a56022409b8c86887b011402480471a76010c5f58f5b0e8a02bc04e87d306520c0c6a08d3f108a13ec1ee442183e2120c21e8785103e111421047859ab207c40248047081a101c700844b10161f4c02480470036005442082f50f093566138843d8b2e3d6c3a280af013a012402280430036005427f843d0fa60f746b18bf3065e0ccc6ac8d6508960bd221ecf5b0e8a13fc057809d07ba1f4c27e88450036005440e830305ea10f440f4f5b9ec2165c7ad4f619082012402380450086006c00a827d109a07c476b8ef50dc21f4c17a881f10160b7c5f88271081a37da7adc27d1099048e04381229ba311c46e84ee588da3b9238dc59b0e3519ee2c18ee68707082c33d4009807a00221c0c3830b4a0e02309c32f004e01320dcc6130b8a012c00281b89eaf00c400f4f4b8b063b8a65ec5831979093612a824d016d133e23684ce9e8708d42d54f418d5e139279fc119054a0a8c1cf80b71e7b03841604f3381be3d1a798c1a91e293cbe22488569e53167c1488ee2834314f40d04f259e2a16ac15e82bb182708ac6094f15854a0a8c05b4f13854608ac15f44cf8926133a788c189096d3c3e4048c5c9e13033c0464f03820a05526b6cd6d02993bfe0d181ee9df3067c160453b8a5e14ec0fc4ef782e605321ebc09d015e0f5a777c21f16a5080e0f382029abb3574215843714913b9624784649da701ac7694ee182f204b2769c2cf003d39b673689fd086e2862736c4351cd903e607280f89da30e9c18c4ecf825a053a766c27912d138ce6188e2f064a38ca5a0c3cf16822c82765c12508c93afe75f856a9d8709ec4a04e75859a007a736c43913ed1e4673687911ce93b0628f853503e53afe1cf83d6873b0e741eb4d399bc6103469c4bed985a10345f64eb59c4e39441418db69d6705140874eb1876e12ea59fc3e1167d3aae0928191029d3a7e0aa8153032204b274dcd8514ae29bc2198a8a9b0b361421b843514993a660ce84d0800301040004e978a4a1daa5c9c1991725048e23f81229d1b11cc2314e8984fa2432737c3b71cdd39e60c980b700fe07ba737c2db0866397258dc43714a518463088ab908622c6a6aeca47086229825f8cd5d17e20ca46ac4e5789ae1b1a727c705029d393623c85a69c970b3418d4e4389ae144271dc5891de129c61f183e114e138e61708e389c0b38144194da19b421bda71cc2df155938c61708e309c6f1bb454a4e3185be2a8224ec479093938b62c88f7e879f0f8c1f38b1e87930f3c1e480b68d271a4c5944e238a221a4c22d4d5b8b36356a710c2eb07fd387e01c81b49c3b06c400f4e1784f624726edcf070dd91b066ed86c099571a346c7405b8b0632ac02d86cf19331abc3934b9199322e42708c3e11b75382e2ca8e890e4d1b9e34386e69c130b8416f8aaa8d170f9c3454e07884a1a144194df985c237e2345c68b08b138162b88bb4875f0ebc1b24dfd9f061ab26fcc2df154537c62d58dd3095137ae170842717b91dce21987728ccf199c35a4de9884e32b26f2c3bb105d07f6122855480b7135c2aa81fd00b62e426efc583197d37762c883e709ae3a2a6edc7270c4e1ada6ecc6ab0e4d3146038855a8ee70efc3b945f5877e17d4628472d8db2135c3964dd589b213ae2c781b709d5374e1d585aa9ba312841a184668d171a2c2084dcb8d2614426e2c2e117b9370e2c18caa9b830b844198dbd8ae213926ddc2e11a1136e611981ba9b630ce413b4daf8dae12d2369c2430da536a67468d8e9b431a3422c4d4d877635326cfced715911b5e35486d69b3b0eec1db8aba996f120c65b4d9b9b1a00dc0a946cd8d3a1b321d1c3a306a5366616d8ec49b2f0eb424184b48cab3b3c59445ad8b5a19541744d9587c60cf421982db076e0fc41b286710d05363e1f184589b1b053c0a980d1011917a62c0858709b217a474a4d89847e080a6c2ca650872291a686c2430c393086032806b013602a46864bdd87c2338258bcb1717ba30846c24b17962e36346c44b17962e2cac2188ab29b1b10ac21b8ac09b170114021810c9b132b842148b489b0b2c7c2168abc9b03010c02381de9afb11f422583fa9af711f474c8c4902a5178671484850bc135de1d283549ae713642894d47867a351a6b6c705020d35ae05184a89acf019c03281529ac30e1c06a83dc9ab71bdc3468b289aa712142f08e809a9b0edc4db4d47876e39ba6a2c3a9062d350e088845c99e716746794d3d859e0d5a345c68b0d2134d62178439158d34be2c38d2e9a6709ec3724d3188fa0ffa697c43909c634b674485949a4f149c65c460d88921832692c2dd14ad348e23785a69a1711bc01c83fe9a131d8c5da4d0787c2341616f87110ec71d8c35a4d0387c62d061f08b4099ef0b8416f8aa899eb10cc16f83f099e70f8c6704ce985c2182a673c25d0575))) (q (q (ReplayFast.packedGroup 6 0x14463085bf008a196432587370611130e1ec847707b905b663d839f01c205b42af8ed107b20f7429184c2888f18c422385009da331ec2af8d198b3214025cec4051f49192e070864a8e6f005c00e806b18e631ec1c98c7109de1cda425cf6f18e51f061198c670dc708d47db4677875231c21a9c35918660d4a097c329025e2f22328cb9f18ed047e112811e81b30ea440f822b01b2005c3718c7a83bb03840ee881f00860ec4325c22b1e8d185e30b8f190cc216fc184800700a10e9e0228fa0873b08ac06c438d89ce3c9c05081031872062c630431780120c1a065c5d7103e032c16682d118f6032418b8b9d0215032600c86e318d63ecc2eb8c6501920b446398063059a31bc40f8c75070234641c6839d18ee12cc19683c30f8219dc328815b173a31821cec4ef0e050c5e1d38413097a0e74254864b0a4e11c41c340cb9da2032c4258c6681970e9c18b84191f41031e06380cb1f4500460e480109f630e5c7d88c70903f207c7da8c60903f207c633817d1f6f09b46364fb5903e062a7d8c395041731cc168884e823f082c08f45638ac60f727d5c0b3013e0f727d3c0c9018a3e8e63285d71791207e40f81d118f53a766378e9d18e1207e05881ba8d37101440f848d0d3619727bfc26f18d93de60e98c7a98b3082c132476782fa03f22efc0dd0bbd1bee0638f7e8c5309b463345d78df631ea0d6c061035a1d9c0e181c705622f2213acc6104ea08d4636424b880610347d14249883231e206cc04301b202da0aecf7900a503c606d810e806701041c6806301960574190832718de31dc01980f118d63ecc2eb86510c0618a47d683bf0566092c12481c503f6316463345d782b6040c630415d819601041c680630cd231ac7d985d71e5a05740af8c6d0ff716a463c466981b23c9a2ebcf2b1016175c7d58c788baf3cac40584030bae056c0ac8fa68baf3ecc1c682c91e560c24273880b0806032c02080630ca2175c30186290cd23c9c7d680a1013e028c25582b30ff612a46338451038a0cfc1dd824a825f018c63d832118de03c46358fb3025e3194065838f0082057c3288fb09f67086410e8c6703aa35927d8c12f18ca12c40af832118de31ec0788c6b01963ebe3018fad8566063a7d5c40d080a31847d4c10318ed3e9e630870518c53e960808c769f4703f4630484b89e631ea3fdc1cf037d1bee07f8c6104e2319c0ea80ff18c209c4633826f1dfa31b20c5c27118cd013e063804e825f0ca41938bc9020a31da02fc0610ff500160dc8609031604bc1368c6d000a017c6118c62800b194437d85bf000a212a7d0c27118c13e7e13a8c6098b3073c0da4c4398b2310c1948e5c98b30c841928c58945f166c517472d83ce1cb27ceca83086a299a765c4731d9528be2ce859f145d34667ce8d1906c231d27cec36306ba31ca62ac0bb18a93e6e0e480529f3300cc02c4f97859e0bd25ffc29517fd179e2f38009001e0c1a7c9c19709a13e4614a828d11313e3e1948321188d3e3626c81170ea133f6146829b19f92e0603280671701372e2cd882e9aeb019c035847108ce03d4032801d002e191c6ba46f9877612ea2f9c1e70be5193e146864e8b97172c37c4d7585ea0e0222bc33d1b96115a38ec5830e3933b60d78002993f3ce4741475f80ca01a43af4115993e04dc6ba4113822604542d846a58d4a33b27c5c0a7014a000c15343b181360ec2150c2a11a82118a7c4cd2d17693e1e2958e9286870d0c24884629f0b0a5c7714f839756041a7bfc4b102be063a7bec3391c853dee2fd800287330dac1f784e486df0dbc06a839907b13dd60d184cc9ee33c1c2704f338232024c68982a3054a3cca309c0c70c253db61e882ee9917066c08745159c460cf428a857d1915325656e8c9516d9388e19e8e228d83079c3604203851e080a72cc60b1a350d5e286833d06ae3962609c3ab18253da60e58c5109c9129e25385aa82a316940a84ec78b1212147634f6788da11e40944f098b4a085a017c02f1e1137f61f184d705c2138419e8dfc9ecb1c4421b8d2c82870f9c0a145af8ac216ba7b0cdd30a9d3d6e11781f89e830a0c50f4f3f87360c72714cf150b5515be2cd856e880311ec2004d798996037c2664ca38b0a3b8a649cc93026e04c46514c93992604ec6bc4ced99da31c2700cceb026633e2676ccfb026633b26c1c13b026e360a6f7c01d05e5345e68f83291a2d359627881be971707fc10d824686e7169c1b98b8b01c20f62026c0230099356604f80b307b135060bd8126991f018402f8c8e8e8b09c43a243a3859e0e8a163c553058e390a69dc46d09261192695c1a7092e3cfc2684ce3890a12da643c583198e15d42b98f3498a70ee416e8beb8aa601c4270484d85be10dc423cd2d09c917e61a7846289c7135c35984e2863f0a4418f829b0bf23ce4143484598a61442420c0391da520b624f8e8c8e5b160c396416f82de049a07cc169080e03e240fc3970eb5202e1c982c9060d0e7606d84bd07391f4e23784648f170114021878a8f4b0a4477846638cfe198a3c5c19b020d1e1608b8e288e8b09bc6f7443d864a3982210c421109a1d144228587087a207c0248045083e109421f87850fa6202c374867f0f1620b441982df10811e2e0248045093e108a3a2c745087a207c212878a8e8b15044208421109a211c390c58b1c15) (ReplayFast.packedGroup 6 0x2840dd40018002004463340019f42000401d8c668003002c00280dd01320024013800f0cb2002c00280dd18ca038463a8099080602e40048bc906520e3c405830b18e6139c63d85af18d20884000815f03b900ee0e68004804f043c20b8c70801f001400781cd18cd003e2df800917920724005800501c231d404c80b900122f245cf8c77082e31c41948052800b02640028c71082e31dc635801118ce08740048bc9038e002c05c8027066631d400780f10c12139c0dc402781320014638841918f2105c63b8009179231ac0088c67001602e40d686070cf2003c63a8391095a0f0c0b68ba7041631ea007c099000a31c420c8c79082e31dc635800b01be31940af84af02b1001601f802718ee026420180050b7e1964007880b18e6002c04e8c75071e1d6c4208c6e804f0024005803f0202038a007c00917920ca40ae400580122f24635801118ce071c04c800b0172012c029802706520cac6378c75173231ec63b8005087e3db2006c42f086a2982005c03d18e20ea40088c671f42026401f8c75007a31c402480091792003c0088c67038e3e9c40f800b18da2e0c634803b09ce185478c85bf001a105c328400d8022319c40f803d18e201240068c6102c2318c0338275016d00ee0058c6d001a00ec0648c60807700fc63a8063007a31c40088c67001e3e9c0048bc9082e106463b8c79066612b431081ad18e619e41e1816d174d002e006803d18e2059c0b5800a801b00346348069007a31c4024881f170e00f433b400d807e31d4031803d18e2003c0088c67043a00245e481c71f4e00ec030805f1e5a139c79d804f18de0b34006404f804e0cbc0274063818631e40088c6700c63e7c636803d18e2012439b85cc8187004463380631f3e31b401e8c710092207c1c8839518ea31cc11a8f2280c700f4638881f01fa106463c839102b900f60ae82fb001e0044633821d00122f240e38fa7103e018c194838f007a31a4034822f016e011463080c70e12030a063c167019231b201ec01118ce00245e4800f038e0bec031803d18da08d406380c918c2052c0338c6302ca1fea064c1690ff5031e0088c6700c20e3c0048bc90652003c10e81c71f4e030e01d8f6a807b18a4008c233018631ea007cc6b18f600440078c6709e60632007c00917920724635800f018e00f4008804918f6207c1368c6d045202dc277874c818f31ac1d48010807b00f46354011807e0042019c3d909863ab2008c03318e2003c40f8c75002231cc0648c6900d23ddc633800917923dbc33085c90652031c7cd40c9802231cc6388c7518f6032463381d301b50326007800917923dbc32f8f0503921852008cc7118ea0e3c0048bc90652031c019800f103e01ac7bb8c670192004463440c9903e0e9c32d401184420042020c22518b100ce6388c7b007a00cc007800917920aa40e68c670196319401f8c750756032463c80410cb9032e15b8fb6819300245e4803f074a212c63a40418c121bea01ec1d918f5003e63d81d9001d00ce2b0822b04d1003e63d856109ce141463d4009801231ea005c24918c100260208c61031e00fc63a80c70bae31940208c6102b600f40198c6b1f66002463884ef109e18840648c7318f230bc2588fae801301046308009081a31e42d48f7e8013175c632804118c200fc63a80c7006631ac7d9838f02b6002400585e7104e0c840078c6f061a3e6427380a1037e062a005c03318d63ecc0208c61007e31d41c785d718ca056c0638009019631dc005838d0619032e1c7815b064e1024065800b0bcd032e193812e80670ec401f8c750bae319440f80d9019631c40198c72831f07540c540418082057601f8c7482b33e9c7d640418132175c632881f0082057c0ac8c7918c61064638803318e6118409640cb874a0e7204cc81f01f90106020866918d501060f680c7103e010463880cb18f20e4407e85d718ca0acc0c786030d32032c04c8c78808301041938fa88083175c63282b3071e01040f68fb3018e05740058f0c83db175c63284b31f5105762eb8c6505660e3c40f815d1e560c1c20180fc82bb031c303818e825f056c204831680c731c4633821d0082031c1c5881f074a0eac6398c7900c60b2409781ed02be05a46328c610bae2e745e4815d101507b67968f2b04960c1a0c6cf790319077603e8c78835b071c7d38f6282db0b344278c7a81e30cac1988e9c81b708cc6b2405181be157c1cf8f94800b31ac6328bc918ce09c40028c60807f014463583ad18f600fc5cc8c6501b62f242af816d18ce09c463080f1000b08740e5803b05663e9c40f807d01fa31e42228fb102be0014273850081e300fc1d68b9901e105b605080c2807f31ac2af839f103e00fc3e08d8b016e01a4634816d18ce13c468c416d838a31dc2af816d0c2a139c68c416d838a3e9c78c85bf0c322f240298331065631bc638811f859a213a01fc55f073e0f741ec8c6b103e12f42648c7918ca3ec40af811f18ce00fc27383a70dc6153c22380b6823f08cc061c4f1187100fe1598fa7103e00fc10e81c5035a00146348bc900d208bc02180b680a331ec2af839f01c205b427381dd09e213bc5e48c6718e20f641ee84c300a231dc25e84c918f231947d880c303da0dcc637405183920cac0288c6f06da31cc1c986170c2a047c6344051804e0b1440f81c904e2)) (q (ReplayFast.packedGroup 6 0xf54285853b0e6a398413e890f120a0b7448147358e6a27d41dd8a048e6b0edc1df8a108a7728ec5038a1305ba0edc73040059106004c77a82d500721e340fd81af0e6a006c2d789571476245c5038a13076e0e64272806d0d5e1b3c53180cd1486142c7b48d1f0ab6316c0e28f59000a19846c840cd84ae14a406682170a76141a531c3d507ca037c5fb49578f1a06bc4ab896784fa240a4abc8830f1a06bc16a8439110b162c13e8847121d1cd600f87350f291e3601c8883002622144ab878d003d1cd613e873492af00e416a8ef50b5e0b3c507889f131a27fc51d83b7114204fc21c858100ee0f6c2ce8b8f14560fe40ee488580720b5444180131dea22144ca8795003e281c2d7889f142622a4465c3b700ee0e62442c03900260b5444289430b5e232c4c1889f084a2264307829717ca27ea4a1c77d003d232e44280390b5e260c2c5889f1996226229cc5390015227e23e8edf1b1a066c184c1550e0a0c22442c2d50872162c42348839dea28dc441858b05aa28d4442884713160b54212860f1dba28a444f859d112f0a5c75d48859dea221451b48839dea28dc4418885835e3a22441cef5146e0ff4698889f084a262c14b8c8714691b3636685548d271a4c2a9485588863e4a427c84f026e04cc67f484f800204c465442038c4e080a0e7c031039e0012425cea501ae0b023a3c3e707ed045608a8746906b160c2c28b32904f209c53d827d123d209e13d827912bd207e1f38a6282db0a440b6480b852a0a447c089008f831f043fdc97704f22a4a3e0c27d04f624923d3ca9b0536290a3b6c76d04f209f4459476d910209ec4394765885610d44ab475b95361d3613c897e8e6f25fc47f824312591c8e06e82b704cd115e26c84568e1316ac26680df09951bee21584608dcf0c0c35246e394aa23140c48ade897b12f41ea4115855a0a64155811517c11b6e5538af905be2c22350c2bb05820694005469991fa23dc16f88f28d270d7428846799d92365c2f24677886e10d44d74005800a0162336c2711aad173e01881b4892335c41388e0e88cf0a5c4c341ff88da12442334029805202fc0ff85ce8cd3304c2d5465f8cbe0532333c14d02aa11cc7704663824e04ac05584710542007a330c1af17560ac404f8127025a11cc776465f8eca05da030c06104363cb2070c0e107b9197615d8f310581196e2148ec50cc60cd232cc65109aa3c1a328c4d50d8d193e08b85f68c97160c794416d87c6045c2cf80110bb612bc0b646418776156a162c2c50b5518ee6c786a11e21035e06b82b0870f01b41c34631802e37ba314c8bb1d62232a30bc3bf17fd185624b85ab1a2618260b981b88c0f045c1f186038c820a1a05dc0bb0f4d17de14d828685f3328c351858505b60edc21981ed097604ec17c4157893e21940ab841c8bcf16ac0bc81b88bc72dbc5ef88ee8baf2fec5b645d18e0e105620a815708c907760ee8468881f16241f384850b2a1b9c2074357876e351c1ab848505ba2d3a029c485076e014a2e5c4850776014a1d3c43f1a89037e06f83a685430d1415045c9817e2e2a1b6c0e106d916fe2958ed88b5f11ec710434388da0d0a026c0bb009916b623b87228aff11bc231405d80ba323a0bbc177025915c614b8cdc8ac7010c7ab45578b0a20d2290c5211d8114d62398eaa86571db46aa4327859a0ffa191c51f07522e1a130c0d104c103ce39285e301e5018e0318c4306560c9c1918c4080c7018c29a8331065a312a29ace53066630f2031c0631ca90e5626a842b0729144e2cf864e89e70b8421a8e5889e3199c73b44e789aa37a42b88c02812f14a404b44d38032071a264c4d509ba16b2259c58b1de112c675b86ec892b067c12844618b0e3bc21cac3950f1d111e2c285da88330e54605440988f2134c2f7440388923b721fbc1171b410f0e23c8f748763155c16043af89aa13aa1d3c39f00150e762c184d51d6e1b1a1cac57109c10e4e14b86fc871b11dc66f438b836e380a031c0631ccd0e2668581b486e735e41ec84ca86db0e7c2b1435f8a8e02dc2518e2886b3160c2c28ab4867f132473d431783be2fd44b8423184620702186c33d0d261442185c117050d0c260178106827b1a5434786df0d4604f425b4229845216aa183c5850b3e193c65b8ee685db3b5c4d542c98a463a4a162c299050d0ad62cf86da84eb127c2f2424b9c122aec16e8afc849313542c6857e846710b42428eea845f3c5425381a084530af460982ba844b0894442828d11050896149828f112d088614b82911329082e0248e7483db16141fb41dd824e04ac0bd846283ab31041af8c3e83a7074c4a3894303a60b6c49c41d390aa250a0e3c38908e20d641c041b98bda16aa0d6c173199a06aa0c7c09b014a06aa0c6c1e71ae5062e2898743050905b614885ca82cf0a6c741863b0569057624a8eca82b308bc0f9412f886a3bc2090c3bb0aa503c62938b4681b3259c26b8962819b14a412b856a819714d406640c985da20e2063c449021d030e018810c8133277c4eb83bb138101ee0bd812c80c7310c1978c4c80bf13545f54053867a0ebc0a1404f885632b2025c2d509c900fe7278106807b0d24100403b803e009e1758d3080231674007c5851b51002e11a8c1c800f0e44060835f08aa04842fb8f1f0cda174419f800700f500260bc8ef6800b) (ReplayFast.packedGroup 6 0x1eec3ce858910990826057809d1f2907e608980ad013a011c021873904d22fd20f2c047008a19b46fa413f887e0bd2089c113027e1eb413e87390ef202b402380450a621ec40fc84d9035e1d740f3828f031609bc1368d36827f044c024804704fa1ce427d84f682271e643dd801b002a16642cb84f909fe1ea43d6873908961e7417a82df0092011c0db8df7060611143d040f389b61322048c58318f901861f58005019a04fc0d881af0b3e1094224844b087e018470e8563074e011404e80ab0f1610840838089024e060c04887eb0646216c4158583105e3b9c75d8321065e122c2428c0517c603cc5ea4091808e16042c580910226097467381df053213ec29881e50ede087c42841e58b2a1ba43578e0b0dda2182048c58b0b2a024437486ef0d5e16ec27281210aa60b541df88390f85044e2cf88290e5603de2c487a48123167c3b788230b221cca030c1af036216bc44f80910586033421f844b0892109400281c3062e0c8c119885910ba2da45878b4f13b22ba447483b700ee000403082d507fe11bc5ad81170bc1018603b83b706d619bc33a86650c4e0cdc19a8209040e009441f82ff043603140f28f3b00c2044c245829f030a03dc2da42338b5e06c40d7889f019a1124225843f046623744e88acb160212445a442338b0600140d780cd089606c42d7889f0646112400d813f046610f21abc5a505f508ce191822901be0a646118f1506ae08cc58188e113a62d64248c2dd119508ce2c1859f0922045c47288d5076e08ca248c3e70b06167c14386030c861214124854b16d510f6066844b089200142cf813f15c2231c11480df18463c541ab8ad707f312143a3435789421f4a191c28f0522225218bc58b036206bc2d7889f019a1094002859f1de20c5c14782910706222416e888c81bf096c06f43178b3e3bc41478291108e223206cc05301b206ee70f83fe81b306ec029813f019a10fc2128f2f1dea169423d846f07f206d400c83a703ae06f40da80190b9e08a43b38261020e060c0d28ebf01b23c5214ec78d18b610f473440d987aa2fd42e683a50a8e036418b858b05390c5e5fa831712fa25041ab894a853b036414e832312de25b402d88fa86470f7c705848512b503664b180d912ca25a44b08d2f126906ee09f80cd087e3bd40dd876704c20b0415281a50342142a029c13f019a10fc0d9801f0b5e014c19382d108fa06ec2d2876704c20b040d2819519760c8c1168f0884c33a9436a8106837704fc114405380a6095406fc1a50581014e0d78ef5019a04fc0dd81d7037a06cc00f85af087e10947978005056208a43b385cd020e1b540c1819b02de037c0058bf50fa6151c1d282d305aa09844b8897d12be25044b4805312950986130829d92d624e44a3896312b20edc76342618b3e139475d829d0d6a0a443c886a910f618a4242887883af36e427b41bb8a16141c1f28bf7034a14e209fc0cd1dea00740538ced00060e9c0dd80730bf6142c27b40cd9b16033404d8ced00de0ac408640cd87fa00e410583fb08f6169476e860f1e5e001477a8841027e03341ea81d7092206bc130449185f608a401c81b50b020a642d4841b0ece04340e781db0922325410f89cb086226ba0ebc5a50072082c06683d5108209840d782fb03ad0e0e1478291110d075e1c184c103b2075c0e6810f09ee1c8c7b044c18706160415d86a1053216a420d87670a9607042808491087210bc69a83991356016c564439995ca087c4d84383816a08ac35042fb82b2147a130c5a5007206d428582610706151c350426185aa098415d8ea50d960a7413e8938853b167c75d829104fa21d2130c22d04c23a9415b810e84c30b041308216845b08b40fc40cd80720a740da83e517ee037c066429d84ba174c67381a51d7e1bd408687670b9a106a09fc84102560bec1cc813f07aa174c06f8ce6827f06bc09f812b05f60b542cf852f09822ba44748b5b13b20edc08b829c8983167c2608895051e3aea297c9c111aa225c5874399807206d41cc8b03155a235408b8a63019a142c58a83bf1b69033606683e487330b541cc8ae90982231a066c26101990e661db839911d22d6c08b8a631b5a36d419e850b0a0e14bc5ba4399876e0b542cf84e507321abc367853b05223aea29dc06d03f6298c066850b11de36d468f8f590ab51306148840f8b3e3aea17dc2d511ca2da45ac8291022e13943568f39050e004e14c8228800b004c002860d08920422002cef5110600141fe83ff1a6220e421f846f025614ec0d781b101220bec51d8a07142622a45138a33132a0b741db848500ee330466180010982324a17dc53b000a220c009883907fa109421f83ff08de103c0d8880f0cb21e0450582fb1c39203e1fe843f084a27e417d89428cb30edc4b3440f93f628ac50683b712ad0bee2c485950dd21a3c2078e8105f60ce4169453b800a0ffc23783fd087e109441c88831dea14ec40783ad110a28ec5038a13144e28cc2c182dd0b2216741f380530cb229042978a3c910b22144b3c95714563b1c512495792ce282c2c5895692cf16247638a0d12af0b74423488593f23b1c4fd480f800a34c41ff846f025620e44418ef5101e259c1fe84251072221413e890e910b221416e827d1209203e51d8a07142622a41db82dd0732368c09b8d0e8f1b203c7c78c4e8a77))))) (q (q (q (ReplayFast.packedGroup 6 0x86c119825d13f20a7c0f8842f13f90a7e2cf89ff0b42321a12ec49f02ae10542a08706846700542cf81c713c2166c501859d13f61dfc236847113fa0f5439a8ba1034a151c792421b8b3a167c4fd81c713c215cc10d8595084a183c73684930785086e2cf89ff0b4232f437441f188da124c21284cd0996055c30289f9085627da0e3c59f0b3a27ec0e389f70c1e112c0f841c78b3e071c4fe83bd03e1071e2cf81c7084a10d42cc8a06838f167c0e381f184f6281a0e3c59f0b36280c2ce89fb0b32071c0f889830b7e14c408442098d463c420f8c59f0b36280c2ce89fb0a62042423885230b3e22640c483eb0b36280c2ce89fb140a04241a482a103aa0eb47648385006e0bd20eac4bb0dae3a12084c59f13fe12ac1f589f50e6a0f541778108838f0fac2cf82a90b36280c2ce89fb08e6188c2d380ad0a4627d425e873505de27fc084c2e1177503362388624815f3e1c4c140ad9d9606e2055c49f083902762d582990509022e2ce8e8e808f1bb4174404589fa074a021c2db003707545e94015819a082476b8d8b0896011400d808b013a165c3e58803019a02b40238043002a1e4c27f8823036a1d0416f82570f0502762a880cd015a1e8c3c4825d1b01022e3e58421015e027441483dd077e1dc41388793065501261928dfa8037033476b8d8b008a1f2c225880304121084057809d008e006c00a85d90b2e06d417a882309f200cc19582df105209c41df8dfa808b0334104842106d6362c22581f1090604240578049008e010c00d8015090a16ac2cb86e10f2608cc195840d0816022c05585d9062e15040da80451eaa08440e3821b0e9501160248047008a010c3bb8d390396306a045c109019a027400a8cd70a623a8c2b0855d036a085c04585bf1062201c68288368157033410481f11b16112c0568ed70b2e1e4c370836b084208cc195840d0156049c242848b0b260aa404e8049002a14140e181af04fe1d4c0448633077e3c5c6648d150e4a369a119c0cd0e2a1df43ec82911b861f84298854105fd042634b80cd819a0f5c084829f008a010c207844f0219042628f842107b60336178829f0eae0764066885b021210943f5836b0b06011402187950b3e041c17880ad053e1d5c12987750e5e0a5c12e886f0306069c1194109815a0a7c066875700860bc412e80af009204243f580e10d95033605680490086006c00a849106d60334084842107be0bd478782f1053e02b439d871504a61d8414b8c870fb11246248844307b61082248c3d7053e103c22743df887210d43e3432b80920114021881d17e20cac6b142f187be0bc414f840f808601140868425015a1e2c002858b081e1c2c1488cc70e91103e03080ac87bf0bc414f80ad00c21d5a1edc043008a041c0c1810d084a0f6a178c043008a041c0c183d7021a113c212842105e20f6e24884830b160f7a1ebc0ad008a010c0d3810685e302b41788f1d0e5d0bc640c87eb053e1d5c0d787950442216c16f840e853f02b4024804304fa1fac178842107b6130415d83d7053e0edc3ff847b0b521e4c0318491089d0f5e13e83db015a1304160818305e210843f583ad07ae1e1c23d883d10320f8c21984bb0d4619fc67a885a898302b42608257038600540da44c185e2108413e87eb038602bc04e804707ba21bc1df84c10392142c70644c184fa1fac43782f108420efc0e1809d015e0f74021850b18b50a7e14f80470086379c0e48c3087b7070c023804307b62fd426d850a87b7070c00a84c10b4d0bc605682f1034e1322178c27d0fd60f6c437852f0e5e02bc055809d0092010c2368f6708ea0bc423b84c3107a20643ff80630b3a16141dc82db098a0a7c30e8dc7026a368a1edc27d0a5e1cbc3f580ad013a012402180150a7211b423a82f108ee20f440c87ff01160f6c3ba83e5098a131c03143db85b616142ce8043052e01dc1ed8cf306662f4a29cc1c309b514be0568479034613260e184c88a3f110c08444fb8dde16ec09044f787c20ad226dc0150fea06d2264c0ad002a169c16084c1842206d221ec485087912460248045084510f614883f688330a44303429f808e010c0e5829e874f0c946e6436b8f1602b219bc1e717210cae1978bf2862f17642a0873d0e92341c3a742c385be135420c4209889a042608480ac83f311bc1ff41e5890a21c209fc59b0bd1044e14685f6818f13546b440ad818e09ec06382c31b1602b4055801b002a1fac13c8757054e1e5414d81f902260c9419481e5062e0824181813f1055082602380450086219c27d810704120caa18bc047008a0c5c6a743358b0a32ca0fcc049008e01140fc431784e237b217fc0af015a027400d80150fbe1f64222844b089a1f2c17a87c7084207c41ee848509ce1f3c3e18ec90a9d0b0e2cc80ab089a07c424181b884371fe43f787c683f31d146a84113808e01140218c1704e22fba063c79902261ed405780ad013a012402380450086086c39c826903f2031c13e87bb088a11343d0842107ba07c41df8bed053f071460f40c783f2086c0568113013a09a439c8799015e01240238043003600540e481cb1bc60ca41928de71bc20f7410480c705e907e610d81f902263a9a10dc1130f6a1ea42c181af0eba1e640228043020e362c3bc8183084a167c147821b0467317c210421b8f32110c22684490f42) (q (ReplayFast.packedGroup 6 0x2b9c57183e3067a0dfc26c8457061a21142128bfd0906045c1d68ad91d3222fa072ca0313fe02f64fd808b867a0b8417b4075817a150407284b1017a1504072808b00ea2ad41c28ab680eb0f7c03a408b817a150404582e101f22b443e686b50d0a16642128cad08a905262a3840a828f3ce42fb40f9817a0f6c045c0e5011602f42a0811106b22b3c573820d0b32109400286f719e61a341b082ca81cb02f42a0835f13e902f62a0808b02220d6400280bd15422ab44fa8a9d154a2a9c1f1858709aa03940b5812f154611e409540e58b0e0014180800f1de204bc1b940bd8a02022c0bb82ef06b2130407c8abb156a2adc245828d0522103c45b84790292051c1ea8ab3077639846b78d1f19a6375c17280e5017a056c78540f981161304280817702220bbc12e82e11abe05a456880f909c905a61708111000a1f341eb816901f2292a0b4c01505c2044403387cd0d661bbc07c8ad7072a3a5421a8abf084a34ac56640f98d6a1a14356868d07c60b2c419845907ea0cec203816901f217ac324848d104a12ac1ea8e6084bb022c2608177022200145678ae915c60a0c12e86fb08c2003c561842509061072260c359000a27fc4fb89fb140e280417083e3097b161c26a8f7086bf27fc1af89f686a305f40dc408b8a82022c1a889f5096301d41ac84b109772a942458aa689630a3c0d789a686a3022c1ac8351157601d44fb83df000a1b642dd83bd08b7048455943df851e06bc4d4435181160d4417083df15a21f3435a86850b3210943c78455888a2afa1efc08b06a20f6e2cc84251b810e5e26a84b086bf0b844fd8a010f9a1ad4342869710650d4604589ff06b20834573800506a20ef456c435187761eda106c28f1362165c0f2c1af0a09022e2a081e506b200140458aa1155a27d454e8aa5154e0f8c2c384d50e3205ae2c38291116a11e455184351d2a0ad4374408b8a0207941778359000a022c55889f715762ad455e8ab704f6291c106833906a20f6c23080910dee1a3479c835f090222dc255811708b636ac1cb869b02d60a1a1edcabb052222dc23c83d515660eec6da82810a3a3892106cabb157a09ec5238ab1000a0834048835f116e045c6d9836186ba1eda1afc00508f22acc1dd819b199d083655d828f052226a445b847907aa2acc1dd8e611ce236d41b0828119a60834712408b8a020bbc1ac800506be0ce41a8808b05c236941ef84bd07c60b8425d83da81170d640028acf13fe2ba457183e304ba118437d808b084a2b0c241841a84bb2b8c5738ae9052222fc23c8ad9086a09721afc50105de0d6422a82e11b4a0d7c56a84bd940a2bd457681170b0e2314279847915bd0d7e170800506be0f7e4fd8ad715a2161c04884f305222b3423c88ba86bf0b846d283e306be0f7c25dc1170976230423c83d515b60eec73044bb89aa1f3435680050b1e17fa22ac0150a02001456789ff0fba2ba4571827b149e115423c88bf0522118437d84251a562b0a22acae707aa2b641dd84351ce236d474a84550de21aa443844b18b1e3dc2180c28f0602269a1b9caa3090610942a38372894727fc50389fd0923162c27941e583ca14642d3440f851e169c29289a887b70b845038a0107be0e543e689f90d6a381c20d428386020f6a0f2c54105060c040f289f5134e2a9c1478aa5070b0d6424541e58a820c0400283850a820d640f2840f13ee26a41478ab709170014258440f85c2103a210c4d5000a1056601858f1e0d103e0028599084a20cc34186810d661f3450089b3051e1bf2206c28f051a265a0f2c35913fe26c4573828f000a1b7c35485991dae0ef42128ac303ca2b62205c0150b2e3c9406f850487d70054792825b0cb90dae00286d285070dac2a08359000a0c041418aa1155a27d454e89a7154a2a9c1f1828f09aa161c7454283860215041778005070a0d64002850107b60a0c4fb8ab713520a3c258428385c2386c1af8da507be0a0c2d48e4687bf0b845038a010b0e13cc1ca89fd092e27e21edc015000a27fc3ee8ab513622ba4571828f0b0e1bec230812f1586109456c84970e110f5e1468090870b27ec5678ab115a226b4718828f01210dae28d85a686bf399472d84551b4907560c481d486571114436431788da0ba217fcabd1c722ba2178c0150bf2007a174c01509261dec384429f887e183a119c579048a1b34275421b84f224d20e3c27b1495001600a859f038e27842ce89fb000a27f4249821b0306133c2cd8a030efe3d0c79e835e821314dc50040058b3e166c50185310b3e166c50180050a46167476c89fa800b12ac1ea859f0e6a08cc2ce89fb093e04242cf89f90956071c4f08a07085e2f04002844e8467167c39a84ab07aa27d4502821b0b36280c5e184af0466281c2a08a0104bb13ec74a42338b3e042210dc0150b3e071c4f0859b140616744fd877f0a8e08cc12e8e29043627f42f281a50b3e0f5439a8ba08437167c10d83bd140d097600a82330b3a167c4fd81c713c2166c50185470efe124c25189fd04ba038417486690a922e8405b873501a60a7a174c0150b3e3c5415b80d317421cd414fc3490a4617c2084c1091dea27da12ec0150b3e16744fd84a3038e27842cd8a030a8e1dfc2a485a9016e06942cf81c705722782119c59f0b3614c4501421b8b3e166c50185310b3e166c501859d13f6) (ReplayFast.packedGroup 6 0x4bc5664277802a0a0400286fd07c6000c2c58169025e3bc426b842504ee16942918add1e661842140c52b04ef2d1c00286fd07c6162c0b48719025e135c12ecadb0a822b72072c045038e07a4147829101ca26b47c388ba81cb01141f1828f06b2001412e858b01ca26d426b80f881cb162c148852b1f0e2d1c46188bd09ae10d4072425d87c60a442918e93168e22f42c584350b2a1ba415a84d50a8223020f4ca05140e07a4501825d00b6260a12ec58b0a562d1c7368e0a83d3162c2918b471cda165437486af0a821bb450041c7808a0d644ff8ae915ce02f403cc58b00f102f6147829113623e1c45f40b9823a02f402280b900ea022c0e380931b862bca0e3c04500ea024c1ac80b901160f8c002827b14a6135c0b486fc812710342958092817302e405ec1c715ad02e61ac8045011601d429180b9017a150452840bd84f6150457740b987c6001426a858f1d16024e14682911d2622aa03ac075140d022e6528a4e80f300140978ef10f6e2b64212842b075a11dc0498ac2808b0d6402280790a62022c5548aa1153a2a941f180b91daa2a9a05cc4d70b1e02f2045c079008a14c41ac808b15622ae40f5833d000a02e40f4408b80f20114298835904ba022c56984d719ae24d41708ed515a21f34356869d09d5022e170808b07c600141cb8ed515d509760028acf15ca0f8c19e8cd90173136405c42538dda08f4101c2030d6d07ae1f38ed7155d07a629b8ab68173163c05c41a99dae2b0a03cc04506b201e45508a9d0a6e0f8c5528aad154e13542c38531155202f600280f880f3011403c8537017905a62c586bc817b005405e81690fa22ac456b8e3115a2161c1ca84f3157e2b3429e822f092e0f4c0d4844309a105a605e83590a6205a455b8ab9067a390c36286ab0dd905a60b4808b15e505ee2c786bc82d30f8c04582e1000a12f457540bd86b22b3c55a853115ca02f429b8ae282b71bac5d940bd87c62ba426c85870179039615a8d1a817b0cf400280b98172144203cc079008a0d6405e8acf156238c4525828d0a6232fc56940bd80f2011405e80e5023a14dc170835902d20a34170815b000a31f4575411d957a09ec52340e58a62011205ec079008a0d640028ab515d2293c1f1828d0a622b9429b8ae30b0e1c3a03cc04513fe27dc4fd85310116280a03ac27b13c1011603a80bd15522a946e18015017a01d403c89f51552011452287c5051e0a4411489a7116a165c0f285a901a902fe00a8229054a02fc79240d5802a08a4152854b1c5202fe1268ef8808b2a945558359017e0a3465f80050db216ec2aa8245008a165a05fc28d097502f603a80791aee0bbc1ac80bd017e03545588e3115a632fc00a87d1051e26b42cc8597084a34241f081af157e14140d98edb003d035605f80d501ca046e19e871c81cb01e405f80d501162aec3e484d7067a01d405e828f051a0a444d48a47116e16642cb84250236039455983bb1aa61114557411b9576141412988451e42367455940d5817e01d406a807881cb00542a58e4d02f614b206ac3db157102fe03a8079017a0d6455a8ae501ca2b3c19e83e315ce1f6c3eb80050dee1b646ad8e911e721a7c33885bb022e046c08e848304ee22fc571809d01aa14440f581e915b2137c157848706ea190417180bf0b61039600a8acf067a1f74002828f051a0a444d88a4f117e166411482a505460394571825d0a9639e212ec42515ce2b641dd8d53088a2b0a072c4d90b1e039205eca0313fe02f44fb407980ea0d6403c8aa1155a2aa454e8aa507c6064a106c4830589064e26b80050b1603e6271860081cb0f8c13b80b98d7a1b1203cc07501722ac44fb8ab9156a0cf438e800506b22ac455c8abb156a2af419e80e5148e135c14888b70b1603e417b819305ca01e20c9c33d1576211471183ad1b3a120c3868ab280f3291c14888b7051e0cf4088845302360a04106830515661b241dd86730d520d9c03c84b881f3135c19e86010ca61afc34a830505022ca2072c33d051a1c7205cc07506b203e407280b903262b540458af083270d6403a80f901ca02e417081930fa22b5c5698cbf176a0a4435a86af11761a14367804f157e162c2798acd092e05aa0c9c35900ea03e407280b904ba064c14183e305c232fc00a82e1000a1f8c5798ce1084a3224695861085070a3c14882e102b600543f18af3136a230c2c584f315ba152c0bdc20d1e2639e404f817b1c5109761ac8005051a1b6435982e1176a09ec579419385c205a205cc015000a2b3c3ee8ae50fae1f6c5748ae707c60cf40c98a4f04ba356c37b8e91022e046c79c8483117e02742d580d503ce07a42a582a507aa2b644d883551c5209f412683bb090e02e47808e3484bb2ba414789b104fa06bc49c420d88f2068c0a7419395ce2b3c19e83e3000a0a346ad86d90dbe3a4408881170ce21aa424188bf01aa2b6421a86f906ea060c036814c81ab00543ee854b0b5608d438f819307b203540f7416b802a152c2d5823518fe1c7a07cc0e501f20054170816b041a1f4456b8ad115a6161c65f84f31f120a4456684250c8a22ea106c2e102d60f8c1068aeb15de37f46dd8cbf086a120c212829115b60f0c460420d87c610820b5c005041a0f5c0b58a4a841b2bac528828d197d05ae00283d702d3294c0adc33d05ed03e65678ae515d2))) (q (q (ReplayFast.packedGroup 6 0x29446d880ea80f301d405780bd15ce2ba455a835900f1039600a854b1c5102be55a8aa515d22b9c2c580af15b2051c05cc4fb0b2902be6528a4f15ce2ad4574800f08da02bc249858b00ea00142ca8ef10dde0a442dd88bf03461c341d683b0815f00543ee8425085604e203ac9ff015e01d400780b902a627d205cc9f70d2e33a435d8cd7120614dc1d78a00815f01d44ff800f140a02bc4fb80e5017227d20bdc0150926056e7a185ab0b5a0a9471483c9074a07fc386812681cb03944fe869702930b8430586cf02410396170877f08da052417489f9084a0f843c786830d661f3450085411b76280a057ca05001e0d64072800513c202bc2df82e481cb28144f089ff00ea27dc00789f501ca27f434b82e10c161a8c367864105661be2072c01513ea0b844f0877f000a124c23682e91e86109422089f907c232b467086831f221acc3e68a010a961c7c6ac81b880eb003c072807502a7149c76c414185c213cc09ec5750aee03c63b184e081cb27fc0078a0500ea02e62df80cd1306016c501407580ea27dc00789f5140e27fc25184930b16011421283c303e101166748d1a801f0d64002800f0172335c29b804515622ad44988ab703d607a2022c13d008a003c05c80e506b203c209ec15b13ed03c62938e9301e204f400a859709f201cc114829902a62b442c7817b07c205020bdc4d5000a376a0a9c59709f203c42938e9302a62b6c4608291041a181a0adc00f06b227fc4fd85371402054e26a83e3000a163c6ed40e5808a003c1ac80e513ee2ad429b8ab7038e122a084c4d502b503960a9810901720114007835901ca024c0bd421b847a0c1a106ced7090a2b120bdccd70a6e05ec10d8a4a82f700141f182f702f6294448c81e989aa163c0db827282f705ec13c893a82f70f8c00284d50602045c0adc58f171217da072c9e119ae07a205cc045001e00140bd80b913ee2ad44d481c70a621cb455c40b9802a02e4022800f0a4e03940ad8b170a7a0a0421a87ed04190a0600a815b162e14f429387d5041b08bc1e8825f034a15ac29b85d30a0d056e21283cd08ee3d4a072c17b008a003c1ac800501ca054c1c1815b15ae1bf43758e950a6e2b420adc15306b20114007817b01ca056c57489b9118e045c2988af309ae1d420c5c58b000a3bc20adc383000a056c37e40e5940e260c2ea8899052e03920bdc00f02f602e20b4c4d702d105ee00a85fb17ee0f9415281a50341054e02285d5001d051e5fe8ad88247021c09181530672350a084c00f01e20112072c0050dfa1bac74a8108801f01141ac8147001e27dc00a81c70f922ac400282290532039416289a881cb00543e482290532071c0028f870501003e0a380e5008a003c56a8a05031626dc1478ed7077a2b2456f8485002a28143f48ad504520a64152860702f623120c5c0150fd214ac7c38b47118a2b7c1488ed7159208a424282990c0d052600a84411e6504e67998ac2801f00541ac804501ca051c09c800f000a000c1148299054a0a0c76b817b070605244d68abf07c216440c5871915a61504568414987c608342a08148841b0e0c106418b89ae079c0c5420d800a0834443805b11850a0e00a822905060ef409e4283853211fc3128398801f27fc4fd83e3130600142cc84250506226414b8ed7077a27e44fe8485001d0a0e00a877f04520a940bdc47f03363b3a0a0ced7157d04e61ac804501ca051c09c859702f61f440a0417b86b20f8c0bd8291000a08320bdc5971f0e1c5c0a0ced7035e141400a82290ece098416081a50a963c5209ec015159e1f7405e88bf15b20f8c11481170532180c24281a8827314ac5a389fd13f60f8c4ff8f87113200142cc84251dae27e42428135001f003c33d8131088d04d6242813902821bcc33e8135195504e609c813d1b1d051e0bd8abb148e01144fb81c715620d640a389a906d6291a0a3c1c7000a3e1c45b86f7022e051a0bdc0e5008a0d640bd82ca841b045c37b83f71e7208320bdc30502f62b5452589ad04860a6c67e8ad30a463a4c45d8513077a0624566417b812600141f1830d050629544db8cfd15e2148c74988c5022e17dc31e854115da13540bd433b95e21504576428387c6024c00286f71e720a0c19d8093000a221c36988aa8677024c74985230676265c1afc05b14a50cee00286d31b8626d2186c093000a2b9c52786d313610c161828a4b04f206bc49a430587c63e1c04980050dee06bc79c828311560c0613c887485ef293c45f8ad9022e166421284450c76121456142cb940a278400280af05960b963698982859706bc0f4c279120502be7c88293015d039602280b901ca2ac44fb8abd06b207a44d482cb053200543e482288597071c00282c5843e2ae42918e930503347445b41e9838e00147c388b70dee045c79c827d050e24c414c8376838f0a3c14889a91f0e22da072c045038e07a40728ad704ee2bd41f18359000a0a044dc85a300b6190c57985231d26231c141c117041a0fda140c277000a3e1c4638117001e168c2418643058909de147829113723e1c46340e586b2011405c81c701ca07a4002827715aa0f8c1408b470a4614ac57889b709ae079c0b4863d05160a1408b82990bde2312140c58b000a04bc56f427784ee162c14189ad0502148c02d8ad28503162c0028280850700142958281968e) (ReplayFast.packedGroup 6 0x165c03680d3084a02b4002888703120c1c12288f309fa26cc1eb82d905ce011a069c0050da626ba056cad9117e26c40c48243060d01b603885bf001d00b6038807506b23e1c0168a55136e3a4c2918cfd15e100b60388f87015e01d4007835900da00b44cb8e930a460d7a016c359001e01d40388093005a02747c3836b1355027624f80ac810313542c68dda805b02bc03c835900ea01c40498f87001e01b42cc84250b2e0f8400285db19c200b416c804785aa0d6400286d90d661bdc34f8ee30d9e0d6c22887b70da615541d682451d921a644da84fd058e26cc3358657008d01b67c38093000a293c56c89b10486343437b85a30dbe0eb479c86270d0a01b4561849f04ea2b940f3809c80db3e1c4d884270f1e0c1c16a81831d9220ec572806d03ce0812038c07900ea0d6403880af01022aec54e8ab31b3a034c2418599084a12d435186a71e5216ec0f488b681a7020455d80af15662a746ce87c900e201e403a8359000a165c3db828f052226a406a88b6810302bc038807900ea003c1ac800503ca120c24f84a103e216642128081153e2a8c1f080d3116a0a4433d86f70bb6060c0988f391e9e0a1a069c0150f8a11cc0cd8f250582034c0aa408185c207ac67486a305c2120c0a4808115821a0c1f086b31b761f3412e41f186b22b9c5528ad915860eec21384b50d461a9c79485bb117e07a60cd83b083cb01e476b81e500e201e42d582a5015e01d41ac80050b3210940f48a9f07c216440f888b505223a2c38c84d7154e150455441f1833603f413082c083d307a45648149158107a617083e1195a36ec34186b303d21f340a4825c83cb01c403c80af00ea0d645738aa515b20eec57387dd000a165c3db828f052226c445f80d581aa0792057c3bd00f101c603c8075001e0d6400280af00e22aec555824b14aa0a340f88adf0dfa1a046f48d9e83e32aac18b8425088207ae56483e1195a1a0c35981e99b761f3419d40e5802a02cc6ac871e810332b44388ac080e302bc03c8075001e0d64002808100e23b8c36780e508b62a72072c0790d2e03920c9cdf9197e2b72072c359001e01d403c80af010200140388ee30d9e0394522812114990396007807500f202bc1ac808100e203940c98a9f1dae01e20c9c0050dfa1aac1708ce10afa300a072c0050da61bf43408cad134e001437e8681195a3b8c3678555048a06bc4974071851a10341488a47148a293445582e108e6169c2928a5309ae13840388120815f01e403a800f06b2293c0028aa5051a2b9c77186cf0102048456c4081889a0c5a03cc075001e0d640028079015e11c40408abd15ea09dc07284830926127c5708b1715960f847718ce10d460b5425a83ad1d922bcc756805b1371039657a8277157a11c40028ead1372039456583e10b221c64577805b0a822bca072c47104ea118c579833903ce2f3a05cc28d000a1bdc79c84710bee04442324081815e01e403a800f06b2039405c80810906127c58b818b051e071c0ad858b051e165437486f10c161aa416a84b5075a3b242df89b51356135c27b4081802a11c40c98425162e055c65381631c52020477641938316162c14785950dd21b0c23885bf019a26d47be846282b716fc4d740b981ca003c0578075028e02e424f818b051a10341488a47149a292429588ab07c2162404385690b29051e13d8e9a8173039400780af00ea11c405c8425162e02b40ab40b98172062a072c015001e02bc249877b02b6039209ec1a7099d039600780af08e2039421282e8827309ec6ae40e5801e01d405780b9190e01e205fc3390e3902e62df840c815f005400780af017e1f2455d8a9d157a039455980b9084a2c5c24f886d075238a406f827d126102e62c580b881cb02fc55e8abb00f22a7403a800f000a11b418b84250b163bc42ca86ef0b761ba4361840f1572135c3498f88817f005405782ef00f2003c07283d5017e1fb45568af505fe2b841dd8139027a397458b849f10da397c1d484af1c5206946e3413d802a1fb4227849f00be2bbc2a580df1c5104e62858e60817f0394057807900ea003c1ac80050272109421a8b1710da37e41d480bf197e0244644854115b502fe21a87d5051e0a4433b80bf117904e60c5828f052204e44d388b508e6169c292858b155216540c986e907c21b0c54f8f7d105903960578079001e124c3bd846d027a2bd4125827d127e2f3406f8ac901ca0e54576413d801e0c5c212807906b204f40c58aad05fe001467086fd0afa1aac601413d801e124c057807900ea0a4409e88c70e1a11b4231836f1dfd04f600a846d0ef6124c09e842508563ccc1e188b8827b124c09c88b50b16068c3868595075a2e34377413985c204f402240af823a01e40578139028e2aac57a8adf190a05020a3c075051a003c1ac80050dfa1bdc3408f3904f62ab417f8ae1055e37a419c8acb093e11ac08885f68273291452b8e9b02822932057c07900ea003c1ac800508da02bc5558af514aa0a3437e8681009e2b2422182e8815f003c03c807506b202bc09c814682d715d4778414780ea0d6400282ff14ae0f5c37e8aef0d5615045da8af2827311b400286fd0d0209ec522804f0b16292402284250c2902be236877b09260a342068291148a295c2d388ab05c214945298bb50d5a1ad4357869f0d0a1b3c027816b1492)) (q (ReplayFast.packedGroup 6 0xec007847d0b4e066c0aa8213058103962a583ea8077003c6be803a80ff3d0c0d081b88077003c31f800f00fe120c072847d000a34c416a803907f600ec212808b0b06139435986ef1766281c52b8af515c22ab4146861a835338ec5244037806e3a7a043c0871d3d00260dc80090b5505460be842280ff003c23e8d310072082c0a0857f1d3e01fc0a88e1e80ff003c6988039035e01fc107850b00b2075c0de8bf51d8624620a9c40d13c20a4c4c1415188fa06c40a0803b02a215fc04f808d1d3d00fe0ed803e82a300ec05f8d7b0afe04b2072c403001d029605280b1016605e40b980e502a60de40a841a18166153a0c9c3e10101052629e8148802b0054792417b802a1c22029c01500a5036600a80d882bb0054334415b802a10220abc0150451054e00a871e819700540654149802a08ba0a0c0151081002e00a800a8077005401d413d802a093208ec0151e2903e600a8d2a81ef00540d040d3802a2e4a05fc0151da502de00a825080eb005470e4071802a1732036c015016d007e00a801e809f120c104404783120a54650402d89261792007c02d001e004e29e8f7b002a013c792400f801e291c009802d19ae09e4498400f80da00b40078013008e11c4038849f0a6216ac611846b07420caa038c00f008e11c407b404780da00b4007804700e201d403680d5005a003c009835901a602bc66b80bf01ee3b5407c8a49158e24cc56282530b7e26aa07cc42707c2149c06a80f914a6294426b8d0905aa16fc4cb81e70dda1ab435b869f0c4e145c1038339070d03e621380050dfa1aac08e813d01f223043fa8189043626ca07cc00509ae0f8407c413d8dda2baa08ec00507c224f449d84d701f3163474540f786b2003c03a802d002601b406a807101a602bc05f8ed501ee2a7c6688ac681ef109c1f08359000a1bf467086ab05c21bb436d40bf99ae293456e81930a6e2b6c49b825302b502be24985ab184634ea038c013035200b429b8ae306b201d403680d5000a0f842c680d30e1e2b92036c02d001e14f403a835908e61fd403680af08e61fd44d48071000a291c37b8f390c46204455c406d805a003c23987f50a7a01b4057c003002a066c68082a504a101b60168013001e11cc03a8359015e034c2ea806d01ee11cc3fa809d081a03e400286fd0dee1a0479c8cd7023a292454f8ac7017e24ca08ecde9148a204455440f9800a269c6f589aa81ef11cc3fa8a4d135e03e456e80f719ae24da07bc2530a6e2b6a05fc23d0406218a057c7f5081a001452789b10c462b940f38093993e1bda036c01509261dec0ae849c808f127c29b80bc8027003c0168153005a01d40078359000a004c55a8047116e0a4436c853109c62ae2023c11d08e601b407c8ab900e2011c55e8005155e2c5c71d4071851e169c29489a8808f02fc4164013802a00b400780470026127c653853d1c52013e12f86a0802701c4069801300ea0d6458b8093009e062c5568acb1c222bca027c0050522231c45a88b911860f84027858909ae17fc33e4093800a2ba445f80f7158501c600a8047005a003c249877b027a0f4c1e58e2880270054023802d001e004c24f8ca70a7a3b2c24a8e288027003c016804701f201b403a8359162e004c0578093000a062c5658af300e20f8426b86850b22194a049c005051e26e44d389b513560b8426b83e10b12155a009c0f90fba2b9404989b1002a004c10f40f988e6188a036c01508e6124c3bd870d0b4e159c1e983cb1e2a0afa023c02d00ea011c036808b01a6035429b80f882230e8423540f9800a0d6437e86eb0222051c07c411186b20bfc65f8af281f33a54553814115b5035614682911155034e298802c80e32ab45658de915c101b6023802d00ea003c1ac849308da14c429b80bd0fea01c403640bd8ba2055a038c53100e101b6206800515ca2b8c2db89b0808f003c04e8047015e01d4206835900da022a057c00f005a024e23987f480e31034036c07100d901e6170839480e3001437e86f70d023ce40388a4514ae013c524407190222aa4579804f158d01b64cb827b1371011e00784730c4600b603a800f00e211c40168abb156a071c0368ead008e26a4049807900b62ae2049c01508e23ab44d482c91572079c0e387c904520a641428dd90c7901b60168ab500e201d40e3800f015e01b403c8dc3157101e60028541156e024416a8ec901263eac0938dd080db033455c8f871352291c3608aba805b003c03c8071005a011c03684710542165c2d98ed7002a08a461187671ba2158c08381a51e49024e291834908e23584764406d80f201c41ac80050592024c5738af11dae01b456440ad82222192049c093005a0d640028ee30d9e066c3cd82c0812701c403c82c9001e11c4756807506b2001414780bd136a0bb4036c4d707c2164407c40478ef605ea016c07106b601e403a800f06b2001404980af005a011c3f387e514aa2b7c37188c50b7e26dc7c286f70b4619342cc8f390bfa109441783071dce090411c8483072216ac1e2829902ca15c41444047815e00b4038807500f2024c0078359000a16642cb8425008e293c4558a4d0c96168c35186270b7e265c036891909fa2944048805b05aa19e4529406d9b12370c0f0803d14a5011e038807501260d6400286d306b2003c03c807100ea024c057802d0b32) (ReplayFast.packedGroup 6 0x39fc006858b0b3616042ca86e9019e068c77140cf8b2606bc70587c0801b00340ce847919ca05540a78229003e1c1408380cf17561984046831703d20d141a1831d05a63c6c749400d8b160df4006827d0706165437486af06fe04ba1c1c59b0b022994539892307c20c5c5428a8309b2376a097c59b0b1604bc3938a6686ff162c1be800d06f3165437486af0e4e0de2141c28313390df673f858b06fa1654374859b0b710df62c585950dd21abc02583798b26081c0d787c086ef2bdc1dd8b2286eb387c6984373966a2bec3288ab8815b11c4056418d933629a40c689e486df0a34149898486d7266414789e286cf29f412e89ea86c327344088a248543126442a424988e20a820b4c5811069059e2cf83f682cb0a340b3411d8b060922003c165000d03e622180f881cb0c5c0d88ced003e047421280e50626022c20d40e5823a0c5c67680610b26039458b411d862e06bc0b48ced023905a618b816900c206bc1b1836706c20bb21b3c3670522119a1b3c89b051e222a1b1c363052e0a3c452436393220a44448431782d20d8c21281af03463b7418b835c86c705a40d783070e42081a1b0c0051eca15dc682435d8672266c14789e486730a4c1468986862f10dc0024307860e268c14789f0860f0a4c146899082d306bc0b442c78886046424b85ed02fa10720ffc0b303fd05a629b816882d70b7c16e8a0882d30ce40b4408b894a022a025c04b1a6105a6183816b02d23cbc2c5824d02723bc20b4c58b02d22c741268ef082d3164c2c58581049a1bf47788425058e183c13d8a7f152e29e41f3816882d705ac22181190a96125c2f683170c2905ae0b58307049a12cc13d8a89086a29b20b5c307049a10fc1fe843b05aa3aec002816b08722d9a0b5c24d02d616041268f3519190c1e19c83068677152c00a4307860e0d7419d84b31e5e04e21aec30706b90d7e2d780c886bb00141ae858b0b2a0c3437440278c7e009c03a430d8d5e16041868ee30af205dc51785c703f10d7613d8e7e86b3124c2f38d3a867709ec1114307860e0ce6676832b8a96022a183c3070a96125c08c844303723e2c0bd8317813e130c42a4307860e00140a3830d8966167c2b9859b02ee16546088a1c860f00142c0843b087e1d6423d846f07fa28bc0d882d50c62082c7718ebb08361a8c2418c9b08723bca064c0c9003d04760ab82a50546152c036819f02390c1640f8a60860318242d542f784f60032176c2ed11420a5c4c642ed851e0a4444642e585ca228414a89ec85d30ba4453828f11250ba6148829713250b961468291116104760ab82c10a96096c08e426b87c61c6a107c20f04d50b660d3810e859709ec13e892a85930a6410f42c796ce10bc5a642c587d2046215fc17d0b550a2e13d8922838307040ef428991c627545b28b571f1a2d8a05bc53d016d08161028293051a263a120c59f0b36244a05bc149013e067c05b42078482081a143c287111e0a444c74287852e0a3c451428584f62a12141c28f13d50a060c4851284ef09f413d890084e7034410b425d83ce045c14542538a5632e2128cc230b5504960f48125092606e20a3c593028d09362cf859b147d054e221815284830a34149898c84730b6c586422f834a02da114c03502a9089606981548447167c2cd89f083d71d940f5421b942a10bc50c400d801a29cc2158a64842732ec10b420d821a035c0854209814602cc0d54207933e0a3c4f6420593420a3c4f741a3844a068c14882971301080e00c81b482ef167c0bb41ff824e1f4a0f5c94d085e253a0d4c2931315068e14a822482b7167c0ad417b892e05ea0c5c54d0a9601b20bbc59b1471056e1478f4a82a7068c111815b0785048623c819d029e05dc085411b8a861514036403b83ce00ea007c4850e2500160078ef50009042625481b881ab12141f38712800b003c03080048173079c607403b867a0f9c08b8c9108b9001605c810915d200ec0078a5715c2160c08d88c70312281c06a80051e521bdc3518f39024226e40d48425087e3b9c565848319c614dc56b8aef0a6215fc26a8af3067217ca090c5291a46062a08dca0708fa025c31189b903d6087c57940b98212003c224860f15ae281c01d8403118e045c06a80b915d1042613d800f021211bc23d8a451496293c007803b01aa14c408d8a528213003c01d80d5021209ec002875914921b9471d40d582a6025c06a41099e5e003a05cc00f08762b2c56b83e7140e295c2c1803b000a14dc0848aee807700ec007806180c20362045c0df002900ee0458a55149e278401d88ab0172003c0ff8a4d0c961b3c3b48121148907fe05c8857001d022e05c85990076035405c800f000a022c2c1827b140e231c37b8f390353183c0c5c64f15ad02e6007844b00760354212800f000a10fc05c81a914ad02e6007843f03fe00ec06a8425000a022c2c182030316281c57a8ae1159606246f28ee7155a120c24280b915ad062e01d80d50315080e00288c71c7622e20ffc449001d07c62d48f61016237c205ec49f017903567c880d513c107ae503829b14ad07960508ea883430adc0ae401b80361fcc1ae836317ad00ee01d800f03ca068208ecf8b023907a6770812d093616aa0f2c47d0b4e11f4698837d1e99068601d800f034211f40cd81551a62312406f80d8838f3b84253812c8343)))) (q (q (q (ReplayFast.packedGroup 6 0x72c2c981cf8082113a0e5c01b039607365798b5316760de45ba41cb8b2e001400d85050a1611340e5815700a20a8c15281a5070a01b20e5c84910a6204c2fa886a81cb1d9c130405f9cc63174787832f1e7e39ca026cc5d1cc60cbc1ca8e728037006c026805f0187164c75281cf1df62c5c2278e0f0186383c3b382711ae1031677d81cc818709b4728405f8176006a026c01b0b2602ec0268195034e2c5c227802b01ca03f46b8827104de383c1188e508057069c2278b1718ba0654015805f01fa030c0da405f9c7e03140e582a903f636e4707821d048e18b479d83c71a4100ae0d3844f162e06947aa82b71ca200ac132822700bd00ae58b844f19aa31740fd81b3042200ac2d382f505de0dc4166835b0d963152026c237021d00ae58b8cd518ba013473185c11e6e00ac36e8e7306b60f5211bc01b0b2608dc22740d7853a001205dc5930a020394285405f84da383a00dc01b1df63a94020c1a7046d006e1548041038609fc31b85c50c6a18b400d81af0362017c58b844f01ae069404480bb1d4a07dc16c40bb889e2c5c0e180ba85db093c036831106da1b2a06bcd4901ad0b6666a8e270b9238fa06bc01b039902ee62e80bb19a9010602f801b05b206540d280d7034e2c5c2278c5d008238fc0e5895512be2504683897680830adc0208e511c4e049c6db8eb51e82281c5138d0714750b6642582370036212c0e6423780a21ca2026cb17089e398c66a8c5d0c2601347398809045b0e6c07041cd889e043a02fc01b00be076c0ec8efb089e0b040ca81c981fa0432010c3710041017e285801b80be212c00d859681bb072470183291c19010e1168c1e80370d2c2cc805f05b2006c7aa82ed184e0af406e81cd06d213bc5d281b3000a08ac06e82370b3210946e9806d0b5637c400e84831aea0bd40218287066e0ee43fb404380d6205c3aa83830092010a19bc3370ab2210c406856d0d9d0bb600d82b700a108b660c8321183501463b3810680370d2c02f82bb045a001416082bb034a0d9c1c28efd1846006c032800a80371664160838f057606941c282d900a20aa47848ead09de002c176806b0682006c01487f7077e1ff21c7c2ef1d5a0e1e1bd8f08870b02a419d436780060cea1a5c05f0a0901260e48025804a0cbc1948df6804b01246ff4023804a008c000434197a62f641908bd485db03040e581c91c660cbc6f042e998560c84616428983be08c415d421985b20e5202fc00505b2017a10ac32f064a358a060c73f042900a66188c09185200a45f3405f80be070c154827f0c6a18dc31c862d0b8a165c0ed805d8b3206bc1ca82ed0a5a07640d880df035e02242ec81c305520b0415d81950202169c10a8481000607d4611801f04620b3c02e83410c56117c1a5828900da030410c82e886830d9c235405180a20b02176c1b101be06bc044838100d6007c1a0801485d30ba46168c05184a00a45f142e986420e3c5f885dd18890b3e5e5827117a10a265cb8e330b922f6202fc1c3055209fc31b85c50b2e1a5c0ed82ef051211c41b8805e85130bbc01081b105ea0b3c0ee805e850f0efc19b405f83620bd400e82ef0cc606bc06f8089038607641608183042a0b3c00e85d91c960b5400a83ab0512017c174838480bf166c14383bf078a017c17642878b360a1c1e28b25070e2d8a1e2c3bf170a317a10ac21501760f1c00043c392be0c0c4bc42eb85d603221d8c94b067a25a21d7ca1b03ce27121ccc1e713910e5e4748a3b08322d6a16ccefb089a3a9416c4395873e0e460708c8305810cde6d7855a851311ac16982d5066e0e1c1448a34870f34147028b3e866f270c591833714310e162cd8dc316622f745a64383856e06846f88d750ff90dfe1bf8ac71572109c56e437f86fe30042148b4486ff2fe4593437d877e2d145938b6506f30b7c6de8c0a86d33eac30c80fd00a2041a1b3c70305a50d0e2c2831d8db21acc16f84e10afa338218bc3030cb50c3652c82e114c90c1e388800482f7395c002415b937e271c4e78d991369003613d800d151e056c006858b061a0c5c535800d044605ec183858b1de210ac1638a76862f0a0c2248a770802294c16a8431108d056e0068a8f02f6268c2c58a87062e29ac21a85950dd2056c4f84317801a2a3c18687b306bd0c360068a5d02f6162c1868f2f14d62c6c022430d8b162a1c18382231de210e4529417b84f600340d78928827f10ac022400d84f6003409f82830b160c342218477063a0c5c3d5817a863b1e7c0bd430d8b16003409f8283063a164c74d80050b2a382c374820706190c7609f852b168e0c7218bcf6500090a0e23d8758827f04fc163800c827f09ec18b85931d360d0c141800d062e068c09f88af133a166c2c085a30c860a7c1b3413f884a166c2c084390db219c414f83fd05aa04fc455428384f60c5c0068edf1b0906a6141828d03510d0e13d831d863a0c5c2c98e9b084a164c0d783fd05aa377c3e0431d863a164c0d7880b0ed90c7613d8317035e0c7421a827d12450c760d7800d1dbe09f448e43178b36162c778858b06f1003613d800c860b067430f4229822e044a0f4c63f06bd04fe4cb8a4b148a0cf41b4400d8b2600340f48a750f82299c1f0842b062e04fc54641e9801a162c64c86e91aba1652097ca7106090036797800c819f166c26b8f70801b) (ReplayFast.packedGroup 6 0x3d4038c06900e901be14b8293116500760ac801c80db160c79a406988de0d3c0ee40638e4e1bb45bc40619a06111a02bc397166500ce2ce859f14650076005801e803716742cf8a2a802f16742cf8a30802b06040a8400b868e0802003ce0f038a38fa001c007000606bc4254003800e212c0038ea50062000c00d801f00ae0aec00a830f0015005616080ff020a107a003c0070036054c003801b002a005c2fd80b6802f006c76b8015000e006c0cd8061191606bc083861f0a16105c1ea8072802b005478e8006802b005400d8003016e001a00ac005000600540378e1f036a00d400b801b1dae142c00e402984722cc2011cb2305b62c1200bc00701ae2e940cf866705790056003801b049e096c0d8819b020e03ec32f806d041e058c23f8ece80272cbc16d8b0a800f001c77d801b0026095c00180228027001c77d801b000e0ed400981af0a1606cc7438255042218bc05d8005088603da009c003000e03e400d400780363b5c00a80170582004c00380c50066188403180290292006a031c3d101a20e02021c323044222a2019c537002900a63af8002802f00a400ac0070026006c00b80330086188406180e7070200d400f830f039606d404180148087004c00b8033000e006c18980e7003e01d401a850b000a0e5418983150702022420b8413020e06540b781a502360d4a019c06900ca000c7848042802f001c0308013045a005c7aa80e707020b4403a850b000a00760718088802f005c032806b1eba0e02003c01b000e0b0415d85a91ea1001e030801d000e006c011c25f0291001e030801d00c6006c0198509000e00e40d98005053a01bc16086471ea1001e030801d00c600cc0098663000e006c0ab82c1034a01c47a84007836a06f42848f5504aa0db4002801b05520a747cb81a1002a12943c880071a2e0374011406f82ba0382019c01300c200740318501051206c4331836d1eaa001428081b10386006c154829d1f2e022c0d08791000e345c011c023023e3d7c0af8c9d1b06170a00ec017003a026c0548ced00063dec019850b05ea035a031c53706560722021c0030a563082009c0131dae006a009c01307aa010c0318ced049e096c03780610362076400d801f000a0c3c07b806d082e065408340cb85f22dba037c01307aa0184039806f00261402037c06300de010a039c2ef01ad01be12d8ced0675018e021801300c201bc065807301ce14241ea801b00c600140d98089003e105c1878107032a04f2065c2ef019501be02180130a16075c11583a901c60434087806f0bbd038e00d8417082609842d5406382ba069a021c0130086072c0218ced00c2004c1ea801b035e06c4177800519b6007c18982d3053a018c0e883a501c6052e08080248087004c030804281c70ae40718107046a052a021c50b039a010c5fa41cd87aa0bbc00281d3008239820e5c5010511072628581d6834f080c18c402984be095c00d800302910096014802481cf00e4105400797d2316c5ed8c0d0aca315c073800682bb02d4051826482670ec44be411f9bae0ca46e740f78d960ecc044404981ee0124192832f1c9103de7228c350652390206fc6a50aca0c94649800101be04cc67540e5865e0ca471540df99f20c9467d40cb8a0e0f5406b40898112032c198832d18b5032e62383331cc1031629385a706e2047c2b5404180820edc1df8948808325bc1dc89448037010400d8ea51e3902960c080a481870e6c1c840899cc639cc1978c5c80bf2bd455683bb15c1017623e847f05dd010600d819b0081012661b83211875006e030801a80873bf415d402984e22fc410a881517e5008601281c5009230b471983211855006e0218021035e3d1400d8029000901360358347003d00a67528efb00522c5c22781db009a150402e83d505de39cc7318321180e39aa02ec1db009a00a47528efb162e113c02b81af0062017c044805d1c2a0aea044ce731cc60e04190862b1cd5017e1cf83dc8017002c1604043803614c4010801b0086017c0ef8089018a33b40d281950576046c11840898bb20a2202fc043004206c404480c30196069c0ca8b1719da007c1b6800504b61b2c1768e4b00bd032e08780c38112073a05dc39f07b102262cb80438042006c0ec80430a020b040d2819519da046a021c01b004206c40ec8ced003e06bc06f82bb0bb2301c70a804300bb0bbc7cb82008087008400d8ced05a60d3400a402190960082015cb07162a2cf47378b6e8043010c00d802b004206940ca8f7b019500ae020805d0b2e00aa02ec01b00a31504282404d9d4a212c1608057032a33b407b40438b2e01040ca81a7089e0722020c051057900862b082c08037006c0108f7b0081008600d80e51ef60082020c2c1032a069407b402182ba0af200dc02100363a9477d401b803600841bf8029089e010442581af018605a45ba89dd11da2d4c59d8af3178e302c3408392808300840ed884b004100a642581db0b2d0086020801b06fe010c22781cb036200a462e8ced003e001402682ef059a00843d740438052165a012c025008500a605d801b039a16640e581c30552006c05d827f0c6e171431a862d0c72076477d81af03a206c4227821901be0b0415d8089020207d4060836318460b3c014800500ba0df416a824d1d762dca0e5c1cb0b32142c015810e8397)) (q (ReplayFast.packedGroup 6 0x38a087c8b114ce2a0c17c8a5a81bf2a4c5ba8a3b19fa2762060c049002e016c0b48045032a06bc00181a3000a0bbc05d80c1162e113c0fb8e1902ba047c061c1b316e903060578016811f023c0fa405b88de05bc0fc4017808a06bc00181a30092005c66b805b00e201bc0fd800501ae1ab435a8f390d0a058c047cd9916a627444088a2680e32c3c5ba8a3b11d22d6c4ec803b169d016e0228049035e005c66b800300de3cbc03b8005008a06bc0018a2f0346072a00bc049000606bc0d180450386030c02d8597077a166460382ef000a0f540f28205084a04ac047810f002e076c06f80c1040622b410480711881016e51781a302d201bc0f081fb00b61bdc79c8163026e0b8463e8a3d04522d7209bcb75147620444ec40a9903621a43cb87bf1002080442f4049809206bc0544049832e1664212800503820bbc66b81370b2e0f54603850d035e011400181c30256081404781d903b604e40f280df039a080c1048e33172e012406086ff068108261df83b91199079610481f2803716742cf89e8802f006c2c181e5002e092c1a18c7d166d07960f2859d0af2167c6298a0c83cb160c1a181c90f6e26ec6a689c28037006c0f2858511ae2cb43738b1883cb3b8c36781e516ce2c3465788e683cb154c0e483bf13a9065e09b81c1008a14c401540a9836202a209dca93152a297c53d8a8b09ce29ba015c2ef000a2c5c22783d5005504de05781c1077a14c40d78045000a02ec177850119b6344466281df027604dc6e48da5032e04a20efc8eb11ba236c16188e8838301cc29880c39e5e000c77a8045006606bc0d18501000a336c09581df00ee3aec03682dd09aa2c4203bcb0f147623a45b48b5b13b201dc0614095820a079475081c080930acc1568e33012a0122102c09f01460422049c1470125080e46f88d911a63704473420185c20f5a044c49f015606e42d5842302f202220ffc1cb000900066498e01000107ee0198b21163e2ce459981f5079e0476321811c83eb2cec4e48811143d07ce757830080df01bc4d288b314be29ec4f98a8100762a620f6c4bf0601016e44a88ed00b623a20f0cb7d162a2d544ef88ef16c200ec52141df934a22cc52f8a8113e6045c03b8c9c8397160c2d186d90c861acc0b186c70ca2135c5bc41958b3e166c520418d831a2a6a04cc9dd0132372c4eb418d83962a4a0a9c1e702c902ce1628119016617b20a3c295051a22a209ec1251a7504e62a481f281d7359c0ca4045835e011205fc0bf0a4101c616d82df119d011602280030a620032034c18d14d501160228003001a150403482fd007d006623c84930ef601d400c82f0807f03ac0ce803f0362054a034c0451e5e01140348003058d01a600181390006003402281a300e201a40d484b280d300b40344071808a000c006854100e207ba086c343000901c6001800d0b26167c0d4802d000a14041778bbd02d6286c16d8a0e808b000c0068071028e046c0868541008a07b4212859f03c2077c436813d1059046e23f8d670235051e0a38003039f15040064147800601c40e780fb03de000c0a341ef834612ca07dc1a3001a167c2b981a904ea077c66380fa807b00f474141df843610ac21a8a22839f000c0d18071039e077c0f084b303db09ec7ce81ed050a0c3404841ed8b021bf435584350dda29a20f0c59d0b3e15cc00d8a17141a13cc51441df81561094022c4b30b3e15cc13d89e513c601144f640ab893e02ac0eac2bf0371073e0d1819f8b1616040cf859f1dc61ba417b8594833f09ec4f789e513ce278c4f684e713d501c6001800d00e2073c23e8d310c7e00e40cf41cf800600340d180710106000c0d481cf096507462ce859f002e2624506889d144227a4514842f07760752041c43f0105073e2c980031a6506a62ce859f04f627a2038c0f506be11bc07a8003001a01c403a860f1a6200e41a78d9b02220bc441687050942041c2a480d280e303d40018071001902f623780bc80d301a40fc803905e504360d4820706ba124408640fb84f627b201ec1e1007901be03789a500de03ea0e6c8210fe20cbc1d341cb9532016c4d241c985261b4a0d0ca99051a29020c0cb3b1392287c4088a6e806f00dc0ca402b805602ec72e416f834207720afc18102dd031e36c80c702bd06ce51d81e713b1069e1048c82834b175c1a141a19a7a0e8c0ff8b9482c7058c50940eb836206bc23c80eb1b1a04b60968e9e82a707bc017c20f011a00bc0a9419f835e065674f801d1b1a04b6046809f02590606147829313e500fe23c819d007d03ae23c8cef01d6123c03a82d1190105be4ca828d1349058e52f89c110222c4a0afc2051bbe2de20aecb3b0732287a0acc3bf16d9054e05081c082a32a6c1468a42827b01ac1688074823f1b640f68ce10d660fb208dc075001705640054111805e3c0a087c22b04cd04361b7836a81ff356415040fb852a225207cc34f05a503de5958b3d07762bfa071c5830e02377c63e8b348187045c18f40bb8176030c59940dd8dfa325c06e40e18b061bf46e18ebb0d5633dc1b940dd96762c4c6e28b5281af02ec068c6ed176a2de2026c1b1009a03160ac820081870b6c16f8b0e81770b7416f8afe816f289c77789d08153022c035834f003d022e1ab81dc8113104c088405f960e017a041c3fb07fa16940a082fa80e7) (ReplayFast.packedGroup 6 0x1940d7854102be05a437e85a301be1aac3218181005a0012032c1af00ca009c698847d036204b46bd4065835e000c00980230a6e0114038806700ca026c0538f8b0e621efc0c7807e80e3008c01b8005008a06bc001815f002614dc019835f03c201bc0388b070b0618741558243056602dc4eb842d013100de2a080128047000c01b813d006e008c23b80030176048201bc02300263a1c02280031e5e02bc0b48541032a057c2d18643006e269445989f31502097454c403782be05a42a081950b46190c37e86ab01be07d401b8307011b23b41148b5e806f065436f8685006e289a03fc2670229008e0d7802280d3051c459829113e501261728048805f160c53d8a81153216441f380ce8047000c00985370a820d6401780450006004c2a0819502be01bc79781690b461b7c321868502c6023c002401380263b5c011404d809a0acc0e6402d85be1392009c0030046335c009802d08fe189403f84831f0e16640f484250b2e00146038d6700ea076c05d808d0a6a0d1407e82d3020e0b540c180bf09ca1ab435a86870d3e1a1435480c700d2032c1f08ee919ea2a12065ca730ee629e2063c0cb0672031a065cc0b096e0fc45a18a230af60f5a063cebb096e167c50c40bf840e05dc05f8a9114ce2a0c2c28c5e817f05bc5918b31138a090c14340bb83da018e092814e805b00b401180130006165c66b8063011a09242d98074811b07c403f4063877a008a026ce3301ca0ba2016c1af009a004a011c1af008a00b4001815f032a02340b480230dfa1aac03140959486277c3d3821f16f902165b581931691008e54981370e86008a016c02d002606bc08d40618066018200ec52308fe007417d808506923a7a046c013004e00b60d7802d0006004c2938ed90a620234022816901be024401981a3000a0b7c05d409182d2065450f8a6f02ba024a046c02d1a4e004a02ec0330b061b642d186b30c861f34060402d835e00b2014cb5b169e00a42428b68805b004c0168283008a000c0d181690362013c238824919de007a027c0330db2168c359864300b900662218018807b23ac5a88b5d0f0a2daa01bcc0b000900b6009803708e2011400181a3005a023401e859f032a22a44f98a3b143e289c51b8349197a109c0278462807b05a40d186d90d6602fc0b481a30db21acc04885a30c8600f404a86ed16f5025637688eb13b62dac14d8243050100f601e80de812328f43768a3a811b00b400980370492011400181a30c1e07e400285010636109404a82d5011a167c5d188a913e6062451b408d9d762a4c4748b7116ee2d3c5b48303177e185a016c037008a000c0d1801303c600b40b48195031a1b642d186b30d7e190c01181f501a20b7c002403f80662dec5aa8b3d16ee02a41f0811c806f011401b81690066000c0d185a30c86001404680c1006600140ef803f01220b7c50f82291641017602e80bf9c6e2a4a054c8ef14861e9c1858b6080bb030402e86ed11d100a6549802900ad02365498a9514f60b0c537405d81821bb401fca3b04522d6a01bc0030346001479780450006140400985af063611ec01983ff05aa3aec1fd8a9311d22ddc01b8b69084a00a40948179176e185a01bca3b11d22dc45ad8b4f022e0c0c6d5401988ee1852009c1af006e3b5c01b80130032335c29685a700ba1dac6bb8e4d0b2e000c60382050362023416981db1ada3af40f940378006011400c8037000a05a406f819502be035a01bc0bf006e011400c81950006057c01f8169162e005c06e80de807f0014009801903ee06c4698863f08fa0fec6cd814101ce0444382812d0afe041c250833f1a620b5402281950006057c75d80c30196037a01bc03f002500be2968e4c803314c40d780191dae004c00c81b1018e15240e38037008a000c01980a90a8e034c0a68501005d031e2398b81093e0bc205fcedf0025006629881af002606c400c8037008a000c177802b180e165c0ed80bf0b4a11cc17d820500d60e94046854901a635b205fcd6701d603e400f4019802611e400c8e4d0a4a06c40754037802634c431f847d035e06c40a080bf006e15fc25085491afa031a065cbad16fe0ca45d440c7802606c40d7847d0c7e140401782248177160c063401781760bfa009c1af0026000c0658531002e127c2d58c2308d60e841a8842281af3adc06b40f7952a297c5408a9915160cf427a4017819601142988cd7002d032e0098ed701ee03fc00181a3008a032c00240f7802602f402280f7002f065400181a303fe005a07bc0ff0006068c0098045000a020c07b408b81160d3c03a40f79dae032e17783d50a0202ec5de8e61160e03dc47780cb162903fe0098119000603fc2f640e3947a289c5098a3b146e139c50f40e196a22ce45888de916d5030651e88eb0c9e2d72024c033152628ec4748b5b1a3a00a614d8a3a80472dd45b880c31ae5005e0d18b0f16ea28ec4748b5b0186045c19e856e8027012400181af0346005c02d80c10b2e335c1de8599180e001417783d5084a07dc0ec81db0026008c0b5859f01c1008e0d184e50d6a1a14011822301c1008e0d18ddf01c6056c12682431761004e0d18177021e04e4009802900460efc5cb8e33075e090c16d89bc827305dc09c816f8b0a05dc67086f707c23ce41b08b4a82732cc4591837711ae2ee45ff40e38686))) (q (q (ReplayFast.packedGroup 6 0x23fc4be891711021cdc4b4803f83ce045c6c94037806e003e2a0800b8006003c00680690016004c01f87c1001a01da01fc03f032a25f44bc895f12aa13641f085851d1500ee03480be8017003c01d800b1e5e014c02780130f8201de034819500af160c77186bb04f20202027c069002625c4045891712ee01dc01ec2d503f100ee007803780060032007c531001d00a613c8a5e801f002c292800f0a66015c0b48029007e00ec02780790a4a14cc2df859f007a02141488036807b167c59c803d11b501e66588b32809f00ec014803f0016003c02b85250a66004c2df859f02d2024c0278079010a0a4447288dd11d6139c46a40858db21bf4359868101c2135438c8c03019d01e62cf8b6910b223a45b88b4f10ba2ddc587829107c20eec6708de50c360cd4745861d05ae0b8c0c28187091203b426e823b0b61013e2cf8b3911b62ccc01ec4d5052201b201dc00b0a4a003c2998057005216fc071402980ae002c00785250a66004c06280290b16004c0058057001e05a413e85950dd200f42df85950dd20244794803a807b30543258876807733a446488d109aa13da014c057001e004c13e890f019a01e2007c05700260304298808d02d200cc0308029001e00ec041803d006f00dc472403d807e2d04148803d0d76013c0428719011d02165b58b4909aa06dc389840509d900ee0b48061001e00fc5a0803300760aa404288e111ca237447588ef090a135415a85ff0aae1af434486a30cfa0b9c348841119c612d41f9845901d205841e08f0a810b0a4401f8033010a032438c8b50819300cc01f829107f2013e38c8b5c807b00fc347803d09aa0ad2007c03f16822ce459588db163e003c590403b82d201a4027402990be00a401d829902ad01860198169115228cc5138a3b146e287c2428427026a018433d81310021031613e81ea8183000c04682fd00ae004c00b87fb007e2d040b48069006602941708f7109aa02fe54a85bd0181029652f82791295005e00b8a6e81330b8463e408d80060232048c59f12a225cc43e895905221bea03cc9071222242403c8904811b026402b801300ea167c2c5876d04f609f4405812f0e32249a03ac0130f81015e001805708de07740a083fe80af002c292862f0026015c034806b014e1fec03b8075011a00fc41381170b060f9c24287130c06135414d8a9480ef00fc03b896880af002c292862f0026024404c827d0b16015c3b68291022e209c21783e7090a1a2c13786028133004c13b4091802609f4145408d84f222ca03bc58312f2257c44084d501a901d67668a8080d72a2c13c897080af09ec490400b8006002a01fc58f0b222d4201dcb69169e2d6c24280568017004c01d800b017e00fc6938090807f0034009818d007e11c41248cef0192032a01fc00d00ce160c0d1804e801700ec0d180130a62002c062806b069203240b48077014a00cc032803f039201d203bc2fd0077004c03b800d013200ec29e80d100e609e404640d188de2e540ee403b80ee0034009803a813302fc03b800d032a068c0ff806680ef02fc0d1801300ee0264009838880ef02fc29880130346034403280770b06013a068c1a30b16074473e8ef0817f02bc0d180bf01a205a402740bf81a2004c05780be81a311d400981ba819f0f8458040cb84f201ca046c169152627cc537859f0119031e70b89230922246a05bc0b71531030e006806f84f22a6201dc03b04f201ba05fc1a3104e06a4259842b04fa385a05dc279134902462988090816f08fc2aa86d10d62375201dc043007502460b4800d032a024403980df04f20232053c91704f227ca052c01301f639f40f74099833e04ec13c809392aa252c4b8897912ee139c4af408f96a2109c59c403b807623fa046ca95032629ea045c97d1bbe25da041c1eb12e2257c213895480e70034120892d00e623fa040c00d152a375454c400f89aa003a03fca9514f60c0c1c5404792d225c44bb888112be10b42c18046807725a44be888112be245c01d894a80eb09e447f407392fa255448b81e70b0a024a032c03315022a4c54a8a7b07ce160c040405b87aa017c1228e3c808b00cc5408a6f116629ec4f98a8b025e161421e4037884e2372011c08d1481005e13c8954802b2384476814311b9004e00985d90006004c0118015093e329c02281af053e057c0b480371d1a01d42a08345032a1bf406f801700b500de0228023002a06bc14f81690006057c65380ab084a022c06f8005032a0c740484015804601140018033002a3b7c0d782c7006e057c0b480df0dfa168c355864300e2060200ac003008a01a40198013035e005429b806502d21bf4355803700ce0244038c0050e220692032c045035e000c0098023002a14dc0348083087e019c1fe858305aa3ae202dc6ab09c900560d780230026000c08c85ed1f1600541898074805b046477281790bd9009e08c80a51c99008e00985d900b6008c01684731ace01d40098537004e011429a80fd08e600ac227834502163a34234814509421534112405b835e01140138037032a000c011806902d2037c0488b170219009e016801308de03d40d7860f03f2016c01385350222050407e8463020e12842a680d280b700b40fc80f500ca0bac02d406791d22ddc4ec80c316d22a4c51d818904860592032c073005b011401980130006) (ReplayFast.packedGroup 6 0x3c019815f003605a401480df0046003c019801702be006c0b486f71e72004c13c801c8053150400b401d922e23fc408854112f9006e014800a803311e40ce8062802f003c019800b002e11fc00c8a9515022a4c26a858f0b0600b453783e30ca63dc438c869505aa048c0af4019802607a40b4801d04f2006a00bc00f0066002c00b8a951502297c54984d50b1e160c0168a6f07c60062016cedf00c9005e009800f0066002c016827902d2005c4bb402d802600cc23e83ff05aa09e44bc891707ae25da014c01306e9003e005800d001e007623f8d67010e0072007c00f0016004c014827b0f8209f4063402980263b7c2c587c11cfa34b4025400f801a002c23c8e4d033a0bf4007814f0a4a0c22013c013012e0dd2011c0471531006e4bc8917125a25544b4897d051a09aa00bc979122e252c4aa828d0131003e08c80270bd9002e005800f0036005c24f85310b5606e40bc8022803714f47bd8149013e08ba00bc00f0a6e006c009800d001600a41418017058e01ac0348a2f0ff6001421983428053004c007800b058e006c006806b005a005c24087f500e6030c3b680bb0b0a00dc01480bb09060b242d54029806e079c014803b1502062411e81648077045c28a4037942628cc6ca8a06805b002c21f83fd05aa004c163801b001a1fec002800d00d2017407b402382fa30cc044401b8a62003e001800e80330b847b84011832a25e448b897d12aa25a409988ff0b1e13642c283e30171003e007801300221d6a007c00f001600440348541032a006c0118a930b06006437e86ab050601c4537402380360044009800b001e15040ca8069014e0a0c0b485a30c8609e404280ad0225006e0078541002201a400d8a991526297c6928dde80370044009800b001e15040ca801b014e008c0b4827900d2168c3218881129625c404283bb015610945ff40238026002c00780110036150400980230b061f02011c069032a004c0538023048a3b8c367805f0ab5008e00989770b061bdc79c829f0109006e034843b005a15040b48a2f00923b8c2d186f70d9e190c34f80231c8607f41d84015847e2692008c1cf001f003c034800b0026004400a8a9313e62a5449685830b3e13542c78e8b00ae09d41418a8107c629ba00ac00f002601a400a81950036015c3e0401b92fa011c4bb4015801600440078069002609d401987fb0b06168c053864304f20212008c00f0022297c54a89f30b3e01a4549839d14ad004613c800f0016004c4a58881122e167c4bc806912ee160c37b80991e72255405e8076801f09f4007801304f6249c48088730b3e0a44009892308c210e448c400f801e002c009843b005a3a1c13e858104f62474493890110e6246c00d892505220262007c00b0026003c059800d0022277c521897f1536178c5be823d02a50046005800f01660034009803b007e2a5405b89a4801f004c00a875b002a003c0d1800b002600ec01e835b04ea01ac01980bb047e00fc4f98a9511661ee43de8a810b1e045c01b8a6f0b0a0f8c0b680110dfa187474580ef01da1a0425683bf01e620ca01fc013001e005413c803a807b0054009800f0076068c01e89f31516269452f859f047e0eec30e8583152500f6009800f002a00ec131850300b500ee1318971122e220439b892d053606242898b9b035a2eba00ac27d002900de141800a802b068c009858104ee167c37e86ab04f6249c3768924801f004c007875b0026002c21d802d002e161401981190bda05f409581bd04c6005405d823f007607244f988b3150206dc08b8d86802b098c48b88810e6e25a408b8d2904e2361a007c00b002600541d682cb001e167c2c081a30f6d005608c82a10bd9003e165802d001e167400d8a2d0466242a007c27d0b0223c40e489008017002c29b803700f2000c01b800f0016004c2a0804f032a05a4009808104f229bc549804314f5003e01b8079001e014c0058037002a15040098075010200f46ef4015806e01e4001803700ce00540308b41002605a40228279007d005601b800f002a014c034408580ee220200ac0370016003c2a08067010a014c04585830066004c2d186f70c861a3412980148103023454c40158102029404788e111ca23742428014811f08a4766408d84f225f2045c01301b21f02042c037001615045208dc31475019e033800306b1019e01b806700f3000c0344067806e003c743800b025615042a58355002601e403340818b0602944598a7b15322a042c884d7022e0f9c32a40798016003c2a08e870026000c05280790b22257c13c8a7a80f306542c185a30c861bf4355807902f6008a03cc58315322a0426b8e8b07ce29ea03bc92d045225a2033cb75147623a45ad8b0f022e0cf42858db2801f000c007404f82d206544be895f12aa25dc021c4d71c5900fe4b8895f1102013c4b4400f801614dc021800b007e073c007801300e606540d1806f008e019a036c1e71c25013e2428166807f004c00580af0a8207dc00682630256013c03680bb047e09e401f406d93be290c4778b7d15362d840f38117047a364a01fc8b313e62a6401f8a808087002c29b80030085011e26b806c8087004c1c48f2f001e00dc0ca8043008e019c2c186f71e7202a40028195008602ec2c186d90d6608fc30e872702b1011e0ca8013125a011c002404f84c6)) (q (ReplayFast.packedGroup 6 0x28c019801f037212a4124802f0002082400d801d05660714439401d84e2352a00cc01d0016060c00c401d8b56002c0c1800306a2041a004c00b0306001c2cc844500120072005c0071dea004c0118009000a002c01e801905de00a2005c00b0026001c2cb85990a0a008c0018445032206640dc83ab1d5e2e040c54023800a009c01180248053001c2cc8003088a165c00581b9005e3eac0e640258016004c00385970a0a000c012810700320752012c0070b32000c00b8597001613bc08081a70049009e01180070b32000c00b8011088a165c77a8013020a2eac081800f1e4e186404f80a30066042401785cf0b7e049c00082090036371c6df81c503a5008e00385990006111477a800b00260084131802900560bbc2df81088043001c77a82ef0026387c010852b1d5a3d6c1bd82168043002c009800700a2165a008c0070b32002c00280030b2e11142128ef5002600445368a7907c2141454885411a0a2a5a00ec107003200e2008c00b002609e4008401980fa041a004c0070b32000c00981051756002200bc0070026036c2cb400f8016004c1158804801305540a6800908e601ea005c0070006004c2cc800f0562112c04f8019001606e200acd4104a1003e0078019000e165c00e8561002e0eb4003800500263b540de8599089600540a5804c803b001c76a8599088a301a00cc0070b2e158429882ef0026387c3fa8f5b070d005600980071daa005c1d68005037a165c2cc84250006111400a85610041005600a891e802f001c2cb855f0026001c76a80050b32007400c8703037a111400b802502fe03f200bc01d0032002e0038599001a111476a870300260ac401881b5001614c42df8016803737cc1378d3e8033003c0038003000a3b5400e85970ac2004c0de85ab006606e40168599088a301c00c82b1004100660038ed5180e165c2b0855d0a6214f400e80050006004c00c801b009a074c5d584d300b100760038003003a16ac0dc802d02fa008c287838d05dd008e0098007003a16ac2cc800308960bbc2ea802300663e62011c1ad020d007600680070b32112c22282ef0baa008c00e810100f900760038599001a112c22282ef0baa008c00980030039008e17780131f320154005824905e9007670f85bf001600dc083401b800e165c00185ab0ac238bc15986091b8d006600e8026802f004c00387f50a7e14a429b809f014612a40df84730b2e001412c80030abe3d6c784802302e20084026891f124e246c00c8922802b001448e8925002a249a008c03b12fe00344b780031256004443f8295000a3bd44a98433003625d2008c03b12fe35f4002800d12de000c495895308662454146801712920b6c0088974802f00ec4bf800512a611fc01a84450c4a005a01ec47f029e20ec5d58eb31f061114382403b84f6000c495403782ea00da00bc01712e900e63b385aa806f12fc0d540358b32001a00cc019124900ce050809f054d00be2778c06805b05cc0ba85aa805702c404f8268805302d47b9401d803a2492000c0010d4a0c844278d7f109e32d46784027924e247418b891e804709cc109401792ba005c4bd40118b06004200ec91d05be246200dc58305be004200ac2df0029006616e84f10ca1005e1f084291a090056181858d0f1e1a0c35c84e88023047c2bc857b01e1003e77a8006801b0ef4003400b813e35aa003c0030016003c04e800b000e003c00985350006003418280fd03d2113c106400d802e002c00780070baa004c0fb8019071200341318b17089e142c00a8010802f001c066800e800f002c007801d013a002c00e800f08e6001c3fa801700360034015800b003a00a200dc00b003a009c00340178016003c239801d000e1fd45c0801303c60ffc2858039003e0c9c74b800d03ae142c00283d5037a005c13c807e802f01041e18e68800f004c003801b001a05a406f815f032a005c0274015801a38fc5e28095048a0052008c26312fa020c47f89170e6e01b2003c02d001e002c23986230036008c2a08b170026140c1318011037a001a011c01b005a113a008c0930022008a016c00b005304f4007402780163a5c00740118b16167c39980108047241c487890d09222412007c003001d00760cd82c1057a199c01a820e802323f447a88f7027e23e2007c00b0026003c2ea8011012e00740068537145e05a40118a951502297c5498a6f09aa0f8c20a402384f200cc0b48979122e25544b4897709aa163c1468f488023003c29b800b003a003400785d5145e008c0b480df00222a5454089f314be29bc4d28a9909aa0f8c19e858f0171004600980108047002c013800e802309e4008401d8a62003e005800f08fe021c00e401782be011c037400f8016005c00c800f0026008c0148541005a2a6c5408a5f15262a2c5378a9907760cf4170836507de218a016c0130e9a0914016828d0342284c51b8a1f14760eec6288862805b004c3e08dc300dd00a60b4803312fe245c496894b12aa25c44bb828d05c20abc2a081328047003c00580170032004c76f847d0a820ffc16a8023005a00a40178a92805b00cc5b0815116ee2df45aa85831bb900a6019802d0052160c5b48b5b161e2d3c2e58b74805b0a340d08a13146e28cc2e58a26805309143e08ddf0c3a2c4c1dd8b6c804725fc4a5897112d2257c2e5897c803b) (ReplayFast.packedGroup 1 0x3400380130b32165c22280030022002c0c1800900322eac0818017001e001479386190062008400a809b013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28471 : (runProg 6 (evenMask 217) (s28471,get4 s28471 0) p28471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s28471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1084,(R (R Z5527 u93 93) u100 100),Z1084,Z1084⟩,⟨(R (R Z2188 u74 74) u122 122),Z6768,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3467,Z7614,Z3467,Z3467⟩⟩,⟨⟨Z288,Z4919,Z288,Z288⟩,⟨Z1455,Z5630,Z1455,Z1455⟩,⟨Z2396,Z6904,Z2396,Z2396⟩,Z3710⟩,⟨⟨(R u76 Z579 76),(R Z5102 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1771,Z5723,Z1771,Z1771⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7101 u74 74),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3878⟩,⟨⟨(R u71 Z751 71),(R Z5222 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1972,Z6005,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7303,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4378 u93 93)⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z5551 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2240 u123 123),Z6815,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3524,Z7674,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4973 u93 93) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1577 u63 63),(R Z5655 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2441 127),Z6937,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3758⟩,⟨⟨Z621,Z5119,Z621,Z621⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R u126 Z2800 126),(R (R Z7168 u52 52) u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4094⟩,⟨⟨Z799,Z5242,Z799,Z799⟩,⟨(R u71 Z2016 71),Z6331,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3183 62),Z7366,(R u62 Z3183 62),(R u62 Z3183 62)⟩,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,(R Z5582 u93 93),Z1196,Z1196⟩,⟨Z2274,Z6858,Z2274,Z2274⟩,⟨Z3595,Z7769,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z338 7),(R Z4997 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5673 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2489,Z7011,Z2489,Z2489⟩,Z3801⟩,⟨⟨(R Z675 u46 46),(R Z5136 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1898,Z5794,Z1898,Z1898⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7225 u52 52),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,Z4154⟩,⟨⟨(R (R Z969 u81 81) u91 91),Z5266,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z2050,Z6675,Z2050,Z2050⟩,⟨Z3352,Z7455,Z3352,Z3352⟩,(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4694,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1229,Z5608,Z1229,Z1229⟩,⟨Z2336,(R Z6884 u74 74),Z2336,Z2336⟩,⟨Z3651,(R Z7810 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z370 71),Z5034,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1729,(R Z5691 u100 100),Z1729,Z1729⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7044 u74 74),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),Z5165,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R u119 Z2911 119),Z7272,(R u119 Z2911 119),(R u119 Z2911 119)⟩,(R Z4206 u100 100)⟩,⟨⟨Z1023,(R (R Z5509 u93 93) u100 100),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z6740 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,Z7580,Z3413,Z3413⟩,(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4560,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5532 u93 93),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z2198,Z6774,Z2198,Z2198⟩,⟨Z3472,(R Z7621 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z294,Z4926,Z294,Z294⟩,⟨Z1471,Z5635,Z1471,Z1471⟩,⟨Z2406,Z6911,Z2406,Z2406⟩,Z3718⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z5106 u93 93),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1788,(R Z5738 u114 114),Z1788,Z1788⟩,⟨(R Z2717 u100 100),(R Z7139 u74 74),(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z3927 u100 100)⟩,⟨⟨Z774,(R Z5227 u93 93),Z774,Z774⟩,⟨Z1976,Z6077,Z1976,Z1976⟩,⟨(R u57 Z3021 57),Z7326,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R Z5559 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,Z6824,Z2244,Z2244⟩,⟨Z3545,Z7699,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z326 71),(R Z4977 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1606,(R Z5659 u100 100),Z1606,Z1606⟩,⟨Z2449,Z6941,Z2449,Z2449⟩,Z3762⟩,⟨⟨(R Z649 u93 93),Z5123,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨(R u126 Z2813 126),Z7177,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4108⟩,⟨⟨Z804,(R Z5248 u100 100),Z804,Z804⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6465,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7379,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1206,(R Z5589 u100 100),Z1206,Z1206⟩,⟨(R u76 Z2281 76),Z6863,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z342 7),Z5003,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),(R Z5677 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7017,Z2498,Z2498⟩,Z3808⟩,⟨⟨Z687,Z5145,Z687,Z687⟩,⟨Z1905,Z5800,Z1905,Z1905⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7242,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u28 Z978 28),Z5275,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2058,(R Z6713 u74 74),Z2058,Z2058⟩,⟨Z3359,(R Z7466 u52 52),Z3359,Z3359⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1233,Z5612,Z1233,Z1233⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6889 u74 74),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3663,(R Z7825 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z398 1),(R Z5045 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1735,(R (R Z5696 u100 100) u114 114),Z1735,Z1735⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z7059 u74 74),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),Z5170,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5841 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2923,Z7279,Z2923,Z2923⟩,Z4220⟩,⟨⟨Z1038,(R Z5513 u93 93),Z1038,Z1038⟩,⟨(R u57 Z2100 57),(R (R Z6746 u52 52) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3427,Z7585,Z3427,Z3427⟩,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4568 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1115 82),(R Z5539 u93 93),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2212,Z6786,Z2212,Z2212⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩,⟨⟨Z298,Z4933,Z298,Z298⟩,⟨(R u62 Z1510 62),(R Z5640 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2429,Z6923,Z2429,Z2429⟩,Z3737⟩,⟨⟨Z599,(R Z5110 u93 93),Z599,Z599⟩,⟨Z1803,Z5745,Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u55 55),(R (R Z7150 u52 52) u74 74),(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u76 Z785 76),(R Z5231 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1986 7),(R Z6133 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7330 u52 52),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4626 u114 114),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1172 71),(R Z5563 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,Z6834,Z2250,Z2250⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z330 71),(R Z4985 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1620,(R Z5664 u100 100),Z1620,Z1620⟩,⟨Z2463,Z6968,Z2463,Z2463⟩,Z3778⟩,⟨⟨Z653,(R Z5128 u100 100),Z653,Z653⟩,⟨Z1833,(R Z5776 u114 114),Z1833,Z1833⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7184,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,Z4116⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R (R Z5252 u100 100) u114 114),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2032,Z6503,Z2032,Z2032⟩,⟨Z3319,Z7385,Z3319,Z3319⟩,Z4454⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4678 u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1217,(R Z5593 u100 100),Z1217,Z1217⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨Z3620,(R Z7792 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z362 71),Z5007,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1698 65),(R Z5682 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z7028,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3828⟩,⟨⟨(R Z702 u94 94),(R Z5151 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1919,Z5809,Z1919,Z1919⟩,⟨Z2878,Z7258,Z2878,Z2878⟩,Z4176⟩,⟨⟨(R u82 Z1000 82),Z5283,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2072,Z6718,Z2072,Z2072⟩,⟨Z3376,Z7474,Z3376,Z3376⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨Z263,Z4724,Z263,Z263⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5617,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u126 Z2382 126),(R Z6894 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3675,(R Z7835 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5059 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1760 u100 100),(R Z5702 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u119 Z2646 119),(R Z7063 u74 74),(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3863⟩,⟨⟨(R u71 Z736 71),Z5176,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1961,(R Z5855 u114 114),Z1961,Z1961⟩,⟨(R u57 Z2936 57),(R Z7288 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4232 u114 114)⟩,⟨⟨Z1049,(R Z5517 u93 93),Z1049,Z1049⟩,⟨(R Z2157 u46 46),Z6756,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3445,Z7599,Z3445,Z3445⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5544 u93 93),Z1129,Z1129⟩,⟨Z2233,Z6810,Z2233,Z2233⟩,⟨Z3517,Z7663,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4967 u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨Z2434,Z6927,Z2434,Z2434⟩,Z3750⟩,⟨⟨Z611,(R Z5115 u100 100),Z611,Z611⟩,⟨(R Z1814 u100 100),(R Z5755 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u119 Z2748 119),(R Z7158 u74 74),(R u119 Z2748 119),(R u119 Z2748 119)⟩,Z4080⟩,⟨⟨(R u76 Z795 76),Z5236,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2007 71),Z6271,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7339,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4636,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1184,(R (R Z5573 u93 93) u114 114),Z1184,Z1184⟩,⟨Z2259,Z6850,Z2259,Z2259⟩,⟨Z3586,Z7720,Z3586,Z3586⟩⟩,⟨⟨Z334,(R Z4993 u100 100),Z334,Z334⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5668 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6986,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3784⟩,⟨⟨Z658,(R (R Z5132 u100 100) u114 114),Z658,Z658⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u119 Z2857 119),Z7216,(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z4138⟩,⟨⟨Z940,(R Z5256 u100 100),Z940,Z940⟩,⟨Z2042,Z6609,Z2042,Z2042⟩,⟨Z3331,Z7417,Z3331,Z3331⟩,Z4461⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4685 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1224,Z5601,Z1224,Z1224⟩,⟨(R Z2318 u46 46),Z6874,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z366 71),Z5018,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1720,(R (R Z5687 u100 100) u114 114),Z1720,Z1720⟩,⟨(R u57 Z2518 57),(R Z7038 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),(R Z5159 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1923,Z5821,Z1923,Z1923⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z7265,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,Z4184⟩,⟨⟨(R u82 Z1009 82),(R Z5301 u114 114),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z2079 u100 100),Z6726,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3385,Z7572,Z3385,Z3385⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z268,Z4912,Z268,Z268⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5622,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u126 Z2390 126),(R Z6898 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨(R Z515 u12 12),Z5064,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5712,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2697,(R Z7074 u74 74),Z2697,Z2697⟩,Z3874⟩,⟨⟨(R u71 Z745 71),Z5185,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨(R u57 Z2942 57),Z7299,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4370 u93 93)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),(R (R Z5523 u93 93) u100 100),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨Z2173,Z6761,Z2173,Z2173⟩,⟨Z3451,Z7606,Z3451,Z3451⟩,(R Z4530 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4554,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u18 18) u54 54),(R (R Z5528 u93 93) u100 100),(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z3469,(R Z7616 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z289,(R Z4923 u93 93),Z289,Z289⟩,⟨Z1461,(R Z5632 u114 114),Z1461,Z1461⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u76 Z581 76),(R (R Z5103 u93 93) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨(R Z2714 u114 114),(R Z7112 u74 74),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3879⟩,⟨⟨Z758,(R (R Z5223 u93 93) u100 100),Z758,Z758⟩,⟨Z1973,Z6007,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7305 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4598 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z5552 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z6816 u52 52),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3527,Z7675,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z322 71),(R Z4974 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u127 Z1588 127),(R Z5656 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),Z6938,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3759⟩,⟨⟨Z623,Z5120,Z623,Z623⟩,⟨Z1820,(R Z5768 u114 114),Z1820,Z1820⟩,⟨(R u126 Z2806 126),Z7173,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4096⟩,⟨⟨Z800,Z5243,Z800,Z800⟩,⟨(R u71 Z2018 71),(R Z6343 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7372,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4652 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,(R Z5584 u93 93),Z1197,Z1197⟩,⟨(R u76 Z2275 76),Z6859,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3596,Z7770,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z339 7),(R Z4998 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R (R Z5674 u100 100) u114 114),Z1659,Z1659⟩,⟨Z2491,Z7013,Z2491,Z2491⟩,Z3803⟩,⟨⟨(R Z676 u46 46),Z5138,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1899,Z5797,Z1899,Z1899⟩,⟨(R u119 Z2863 119),Z7232,(R u119 Z2863 119),(R u119 Z2863 119)⟩,Z4160⟩,⟨⟨Z970,Z5270,Z970,Z970⟩,⟨Z2052,Z6679,Z2052,Z2052⟩,⟨Z3353,Z7461,Z3353,Z3353⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4696,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1230,Z5609,Z1230,Z1230⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z6885 u74 74),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3653,(R Z7813 u52 52),Z3653,Z3653⟩⟩,⟨⟨Z386,(R Z5036 u114 114),Z386,Z386⟩,⟨Z1730,(R (R Z5693 u100 100) u114 114),Z1730,Z1730⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),(R Z7046 u74 74),(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,Z3841⟩,⟨⟨(R u7 Z719 7),(R Z5166 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,(R Z5838 u114 114),Z1937,Z1937⟩,⟨(R u119 Z2914 119),Z7273,(R u119 Z2914 119),(R u119 Z2914 119)⟩,(R Z4208 u100 100)⟩,⟨⟨Z1025,(R Z5510 u93 93),Z1025,Z1025⟩,⟨(R u57 Z2089 57),(R Z6741 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7581,Z3415,Z3415⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4562,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1103 82),(R Z5533 u93 93),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2202,Z6775,Z2202,Z2202⟩,⟨Z3473,Z7624,Z3473,Z3473⟩⟩,⟨⟨Z295,Z4927,Z295,Z295⟩,⟨(R Z1472 u25 25),Z5636,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨Z2408,Z6914,Z2408,Z2408⟩,Z3719⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u92 92),(R Z5107 u93 93),(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R u76 (R Z595 u74 74) 76) u92 92)⟩,⟨Z1790,(R Z5739 u114 114),Z1790,Z1790⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7145 u74 74),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4050⟩,⟨⟨(R Z779 u12 12),(R Z5228 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1977,Z6079,Z1977,Z1977⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7327,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5560 u93 93) u114 114),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2245,Z6831,Z2245,Z2245⟩,⟨Z3546,Z7705,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z327 71),(R Z4979 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1611 28),(R Z5660 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,Z6963,Z2454,Z2454⟩,Z3763⟩,⟨⟨(R (R Z650 u73 73) u93 93),Z5124,(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z7181,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4110⟩,⟨⟨Z808,(R Z5249 u100 100),Z808,Z808⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6469,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7381 u52 52),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4664,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1207,(R Z5590 u100 100),Z1207,Z1207⟩,⟨(R u76 Z2284 76),Z6864,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3614,Z7782,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z343 7),Z5004,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1680,(R Z5678 u100 100),Z1680,Z1680⟩,⟨(R Z2501 u128 128),Z7022,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3823⟩,⟨⟨Z693,Z5146,Z693,Z693⟩,⟨Z1908,(R Z5803 u114 114),Z1908,Z1908⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7243,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,Z4170⟩,⟨⟨(R u28 Z987 28),Z5278,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2064,Z6714,Z2064,Z2064⟩,⟨Z3372,Z7468,Z3372,Z3372⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4712,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1234,Z5613,Z1234,Z1234⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6890 u74 74),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3665,(R Z7828 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z405 1),Z5049,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1743,(R Z5698 u100 100),Z1743,Z1743⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z7060 u74 74),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3860⟩,⟨⟨(R u7 Z725 7),(R Z5172 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5845,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2930 u128 128),(R Z7281 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4224⟩,⟨⟨Z1041,(R Z5514 u93 93),Z1041,Z1041⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨Z3430,(R Z7586 u52 52),Z3430,Z3430⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4576,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R Z5540 u93 93),Z1118,Z1118⟩,⟨Z2220,Z6787,Z2220,Z2220⟩,⟨Z3503,Z7639,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z304 7),Z4934,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1515 62),(R Z5641 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u127 Z2430 127),Z6924,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3738⟩,⟨⟨Z602,(R Z5111 u93 93),Z602,Z602⟩,⟨Z1805,Z5748,Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u55 55),(R Z7152 u74 74),(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,Z4072⟩,⟨⟨Z788,(R Z5232 u93 93),Z788,Z788⟩,⟨(R u7 Z1990 7),Z6245,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7332,Z3071,Z3071⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4628 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5564 u93 93),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2253,(R Z6837 u52 52),Z2253,Z2253⟩,⟨Z3582,Z7713,Z3582,Z3582⟩⟩,⟨⟨(R u71 Z331 71),Z4989,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1623 28),(R Z5665 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2472,Z6974,Z2472,Z2472⟩,Z3780⟩,⟨⟨Z654,(R Z5129 u100 100),Z654,Z654⟩,⟨Z1836,(R Z5777 u114 114),Z1836,Z1836⟩,⟨(R u119 Z2854 119),Z7185,(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z4124⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5253 u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2033,Z6577,Z2033,Z2033⟩,⟨Z3321,(R Z7386 u52 52),Z3321,Z3321⟩,Z4456⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4680 u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1219,(R Z5594 u100 100),Z1219,Z1219⟩,⟨Z2308,Z6870,Z2308,Z2308⟩,⟨Z3627,Z7798,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z363 71),Z5009,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5683 u100 100),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2506 u128 128),(R Z7029 u52 52),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3829⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5154,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1920,Z5812,Z1920,Z1920⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z7259,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,Z4178⟩,⟨⟨Z1003,Z5290,Z1003,Z1003⟩,⟨Z2076,Z6723,Z2076,Z2076⟩,⟨Z3378,Z7476,Z3378,Z3378⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z264,Z4908,Z264,Z264⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5618,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R u126 Z2384 126),(R Z6895 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3677,(R Z7844 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R Z462 u12 12),(R Z5061 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5703 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2649,(R Z7064 u74 74),Z2649,Z2649⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5178 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1962,(R Z5857 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2938 57),Z7294,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4244⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z5519 u93 93),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R Z2159 u46 46),Z6757,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3446,Z7600,Z3446,Z3446⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),(R (R Z5545 u93 93) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6811,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3519,(R Z7665 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z318 71),(R Z4969 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u27 Z1554 27),Z5650,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u127 Z2437 127),Z6928,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3754⟩,⟨⟨Z615,Z5116,Z615,Z615⟩,⟨(R Z1815 u100 100),Z5757,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u119 Z2749 119),(R Z7159 u74 74),(R u119 Z2749 119),(R u119 Z2749 119)⟩,Z4084⟩,⟨⟨(R u76 Z796 76),Z5237,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u71 Z2010 71),Z6305,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7347,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4428⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4640,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1189,(R (R Z5575 u93 93) u114 114),Z1189,Z1189⟩,⟨Z2269,Z6851,Z2269,Z2269⟩,⟨Z3589,(R Z7721 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z335 7),(R Z4994 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5669 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6987,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3786⟩,⟨⟨Z663,(R Z5133 u100 100),Z663,Z663⟩,⟨Z1873,Z5784,Z1873,Z1873⟩,⟨(R u119 Z2858 119),Z7220,(R u119 Z2858 119),(R u119 Z2858 119)⟩,(R Z4142 u100 100)⟩,⟨⟨(R (R Z964 u81 81) u91 91),Z5258,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨Z2044,Z6611,Z2044,Z2044⟩,⟨Z3335,Z7428,Z3335,Z3335⟩,Z4462⟩⟩,⟨⟨⟨Z194,(R Z4686 u114 114),Z194,Z194⟩,⟨Z1225,(R Z5602 u114 114),Z1225,Z1225⟩,⟨(R Z2319 u46 46),(R Z6876 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3645,(R Z7806 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z367 71),Z5019,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1723,(R Z5688 u100 100),Z1723,Z1723⟩,⟨(R u57 Z2521 57),(R Z7040 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3835⟩,⟨⟨(R u7 Z710 7),Z5161,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,(R Z5826 u114 114),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7266,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u82 Z1012 82),Z5305,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2080,(R Z6729 u52 52),Z2080,Z2080⟩,⟨Z3386,Z7573,Z3386,Z3386⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨Z269,Z4914,Z269,Z269⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5623,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u126 Z2391 126),(R (R Z6899 u52 52) u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨(R u76 Z526 76),Z5066,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨Z2699,(R Z7075 u74 74),Z2699,Z2699⟩,Z3875⟩,⟨⟨(R u71 Z746 71),Z5187,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1968,Z5866,Z1968,Z1968⟩,⟨(R u57 Z2943 57),Z7300,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4372 u93 93)⟩,⟨⟨Z1076,(R (R Z5524 u93 93) u100 100),Z1076,Z1076⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6764,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3456,Z7607,Z3456,Z3456⟩,Z4540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4556,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1100 u54 54),(R (R Z5529 u93 93) u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2194,Z6772,Z2194,Z2194⟩,⟨Z3470,Z7618,Z3470,Z3470⟩⟩,⟨⟨Z291,Z4924,Z291,Z291⟩,⟨(R Z1469 u25 25),Z5633,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u76 Z590 76),(R Z5104 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1777,(R Z5732 u114 114),Z1777,Z1777⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7114 u74 74),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3881⟩,⟨⟨Z762,(R Z5224 u93 93),Z762,Z762⟩,⟨Z1974,Z6009,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7320,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R (R Z5553 u93 93) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,⟨Z3531,(R Z7680 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z324 71),(R Z4975 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1589 127),(R (R Z5657 u100 100) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2444 127),Z6939,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3760⟩,⟨⟨Z629,(R Z5121 u114 114),Z629,Z629⟩,⟨Z1822,Z5769,Z1822,Z1822⟩,⟨(R u126 Z2807 126),Z7175,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4100 u114 114)⟩,⟨⟨(R u76 Z801 76),Z5245,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6425,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 Z3207 126),(R Z7375 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1200,(R Z5587 u100 100),Z1200,Z1200⟩,⟨(R u76 Z2278 76),Z6860,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3606,Z7771,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z340 7),(R Z4999 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5675 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R Z7014 u52 52),Z2493,Z2493⟩,Z3805⟩,⟨⟨Z680,Z5141,Z680,Z680⟩,⟨Z1902,Z5798,Z1902,Z1902⟩,⟨(R u119 Z2864 119),Z7233,(R u119 Z2864 119),(R u119 Z2864 119)⟩,Z4162⟩,⟨⟨(R u28 Z975 28),(R Z5271 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2053,(R Z6693 u52 52),Z2053,Z2053⟩,⟨Z3355,Z7462,Z3355,Z3355⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4698,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1231,Z5610,Z1231,Z1231⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z6886 u74 74),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3654,(R Z7815 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z389 1),Z5040,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1731,(R (R Z5694 u100 100) u114 114),Z1731,Z1731⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z7047 u74 74),(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5167,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5839 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2916,Z7274,Z2916,Z2916⟩,Z4212⟩,⟨⟨Z1028,(R Z5511 u93 93),Z1028,Z1028⟩,⟨(R u57 Z2091 57),(R Z6742 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3422,Z7582,Z3422,Z3422⟩,(R Z4501 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1108 82),(R Z5534 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2207,(R Z6777 u52 52),Z2207,Z2207⟩,⟨Z3498,(R Z7625 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z296,(R Z4931 u114 114),Z296,Z296⟩,⟨(R u62 Z1504 62),(R Z5638 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2426 u63 63),Z6919,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3733⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u92 92),(R Z5108 u93 93),(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R u76 (R Z596 u74 74) 76) u92 92)⟩,⟨Z1791,(R Z5740 u114 114),Z1791,Z1791⟩,⟨Z2719,(R Z7146 u74 74),Z2719,Z2719⟩,Z4052⟩,⟨⟨(R Z780 u12 12),(R (R Z5229 u93 93) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1981 7),Z6083,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7328,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4398 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4622,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z5561 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2247,Z6832,Z2247,Z2247⟩,⟨Z3547,Z7706,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z328 71),Z4981,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1612 28),(R Z5661 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z6965,Z2459,Z2459⟩,Z3775⟩,⟨⟨(R (R Z651 u73 73) u93 93),Z5125,(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1829,(R Z5774 u114 114),Z1829,Z1829⟩,⟨(R Z2821 u114 114),Z7182,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4112⟩,⟨⟨(R u1 Z823 1),(R Z5250 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2030,Z6473,Z2030,Z2030⟩,⟨Z3317,Z7383,Z3317,Z3317⟩,Z4450⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4666,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1210,(R Z5591 u100 100),Z1210,Z1210⟩,⟨(R u76 Z2287 76),Z6865,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3615,Z7783,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z344 7),Z5005,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1689 65),(R Z5680 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),Z7024,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3826⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5148,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1909,(R Z5804 u114 114),Z1909,Z1909⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7245,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,Z4172⟩,⟨⟨(R u82 Z997 82),(R Z5279 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2070,Z6715,Z2070,Z2070⟩,⟨Z3373,Z7469,Z3373,Z3373⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨Z247,Z4716,Z247,Z247⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5614,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 Z2377 126),(R Z6892 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3670,(R Z7830 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z447,Z5052,Z447,Z447⟩,⟨Z1756,(R Z5699 u100 100),Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R Z7061 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨Z728,Z5174,Z728,Z728⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨(R u57 Z2933 57),Z7284,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4228⟩,⟨⟨Z1046,(R (R Z5515 u93 93) u114 114),Z1046,Z1046⟩,⟨Z2145,Z6753,Z2145,Z2145⟩,⟨Z3441,Z7597,Z3441,Z3441⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1121 82),(R Z5542 u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2222,Z6788,Z2222,Z2222⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 Z1516 62),Z5645,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2431,Z6925,Z2431,Z2431⟩,Z3739⟩,⟨⟨Z605,(R Z5112 u93 93),Z605,Z605⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z7153 u74 74),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u76 Z790 76),(R Z5233 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1992 7),Z6257,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7336,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4632,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5566 u93 93) u114 114),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2254,Z6848,Z2254,Z2254⟩,⟨Z3583,Z7718,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z332 71),(R Z4991 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1630 u64 64),(R (R Z5666 u100 100) u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6976,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3782⟩,⟨⟨Z655,(R Z5130 u100 100),Z655,Z655⟩,⟨(R Z1839 u52 52),Z5779,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u119 Z2855 119),Z7196,(R u119 Z2855 119),(R u119 Z2855 119)⟩,(R Z4134 u93 93)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z5254 u100 100),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z2038,Z6579,Z2038,Z2038⟩,⟨Z3325,(R Z7390 u52 52),Z3325,Z3325⟩,Z4458⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4682 u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1222,(R Z5595 u100 100),Z1222,Z1222⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨Z3632,Z7799,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z364 71),Z5010,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,(R Z5684 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z7032 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5155,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1921,Z5814,Z1921,Z1921⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7260,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,Z4180⟩,⟨⟨Z1006,(R Z5292 u114 114),Z1006,Z1006⟩,⟨(R Z2077 u100 100),Z6724,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3382,(R Z7477 u52 52),Z3382,Z3382⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z266,(R Z4909 u100 100),Z266,Z266⟩,⟨(R u27 Z1358 27),(R Z5619 u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2386 126),(R Z6896 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3679,(R Z7846 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z493,Z5062,Z493,Z493⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5705 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u119 Z2658 119),(R Z7071 u74 74),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3868⟩,⟨⟨(R u71 Z740 71),(R Z5180 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1963,(R Z5858 u114 114),Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z7296,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4246⟩,⟨⟨(R Z1072 u81 81),(R (R Z5521 u93 93) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2161 u46 46),Z6758,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3447,(R Z7603 u52 52),Z3447,Z3447⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4592,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R Z5547 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6812,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3521,Z7668,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z319 71),(R Z4971 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u27 Z1564 27),(R Z5653 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,(R Z6930 u52 52),Z2438,Z2438⟩,Z3756⟩,⟨⟨Z618,Z5117,Z618,Z618⟩,⟨(R Z1816 u100 100),Z5758,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2761 119),(R Z7160 u74 74),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4088⟩,⟨⟨(R u76 Z797 76),Z5240,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2012 71),Z6325,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7349,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,(R Z5579 u93 93),Z1193,Z1193⟩,⟨Z2271,Z6856,Z2271,Z2271⟩,⟨Z3593,(R Z7725 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z336 7),(R Z4995 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5670 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z7003,Z2485,Z2485⟩,Z3787⟩,⟨⟨Z664,(R Z5134 u100 100),Z664,Z664⟩,⟨Z1879,Z5786,Z1879,Z1879⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7221,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,Z4150⟩,⟨⟨(R (R Z967 u81 81) u91 91),(R Z5262 u114 114),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨Z2046,(R Z6623 u52 52),Z2046,Z2046⟩,⟨Z3341,Z7438,Z3341,Z3341⟩,Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4687 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1226,Z5604,Z1226,Z1226⟩,⟨(R Z2320 u46 46),(R Z6879 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3647,Z7808,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z368 71),Z5027,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1724,(R Z5689 u100 100),Z1724,Z1724⟩,⟨(R u57 Z2522 57),(R Z7041 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3837⟩,⟨⟨(R u7 Z713 7),Z5162,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨(R u119 Z2905 119),Z7267,(R u119 Z2905 119),(R u119 Z2905 119)⟩,Z4202⟩,⟨⟨Z1015,Z5308,Z1015,Z1015⟩,⟨(R Z2081 u100 100),(R Z6732 u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3388,Z7575,Z3388,Z3388⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨Z270,(R Z4915 u114 114),Z270,Z270⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5625,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u126 Z2393 126),Z6901,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R Z5067 u114 114),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1767,Z5714,Z1767,Z1767⟩,⟨Z2701,(R Z7076 u74 74),Z2701,Z2701⟩,Z3876⟩,⟨⟨(R u71 Z748 71),Z5188,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1969,Z5869,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7301,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z1078,(R (R Z5525 u93 93) u100 100),Z1078,Z1078⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6766,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4558,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u18 18) u54 54),(R (R Z5530 u93 93) u100 100),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z2196,Z6773,Z2196,Z2196⟩,⟨Z3471,Z7620,Z3471,Z3471⟩⟩,⟨⟨Z293,(R Z4925 u100 100),Z293,Z293⟩,⟨(R Z1470 u25 25),Z5634,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2403,Z6910,Z2403,Z2403⟩,Z3716⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),(R Z5105 u93 93),(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7122 u74 74),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,(R Z3918 u93 93)⟩,⟨⟨Z773,(R Z5225 u93 93),Z773,Z773⟩,⟨Z1975,Z6065,Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z7321,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4608,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),(R Z5557 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,Z6823,Z2243,Z2243⟩,⟨Z3534,(R Z7683 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z325 71),(R Z4976 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5658 u100 100),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u127 Z2446 127),Z6940,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3761⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z5122,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1823,Z5770,Z1823,Z1823⟩,⟨(R u126 Z2812 126),Z7176,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4104⟩,⟨⟨(R u76 Z803 76),(R Z5247 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u71 Z2021 71),Z6427,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7378,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4444⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1203,(R Z5588 u100 100),Z1203,Z1203⟩,⟨Z2280,(R Z6861 u52 52),Z2280,Z2280⟩,⟨Z3608,(R Z7774 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z341 7),(R Z5000 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R Z5676 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,Z7016,Z2495,Z2495⟩,Z3806⟩,⟨⟨Z682,(R Z5142 u114 114),Z682,Z682⟩,⟨Z1903,Z5799,Z1903,Z1903⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7235,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,Z4164⟩,⟨⟨Z976,Z5273,Z976,Z976⟩,⟨Z2054,(R Z6695 u52 52),Z2054,Z2054⟩,⟨Z3357,Z7463,Z3357,Z3357⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1232,(R Z5611 u114 114),Z1232,Z1232⟩,⟨(R Z2345 u125 125),(R Z6888 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3658,Z7823,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z392 1),(R Z5044 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1732,(R (R Z5695 u100 100) u114 114),Z1732,Z1732⟩,⟨Z2613,(R Z7055 u74 74),Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u7 Z722 7),Z5168,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5840 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2920,Z7278,Z2920,Z2920⟩,Z4216⟩,⟨⟨Z1032,(R Z5512 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z6743 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7583,Z3425,Z3425⟩,(R Z4503 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4566 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1114 82),(R (R Z5536 u93 93) u114 114),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2210,Z6785,Z2210,Z2210⟩,⟨Z3500,(R Z7628 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z297,Z4932,Z297,Z297⟩,⟨(R u62 Z1509 62),(R Z5639 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,Z6920,Z2428,Z2428⟩,Z3735⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R Z5109 u93 93) u114 114),(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R u76 (R Z598 u74 74) 76) u92 92)⟩,⟨Z1802,(R Z5741 u114 114),Z1802,Z1802⟩,⟨Z2738,(R Z7147 u74 74),Z2738,Z2738⟩,Z4056⟩,⟨⟨(R Z783 u12 12),(R Z5230 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1984 7),Z6087,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7329,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,(R (R Z4400 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4624,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5562 u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2248,Z6833,Z2248,Z2248⟩,⟨Z3550,Z7707,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z329 71),Z4984,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1614,(R Z5663 u100 100),Z1614,Z1614⟩,⟨Z2461,Z6966,Z2461,Z2461⟩,Z3776⟩,⟨⟨Z652,(R Z5127 u100 100),Z652,Z652⟩,⟨Z1831,(R Z5775 u114 114),Z1831,Z1831⟩,⟨(R u119 Z2852 119),Z7183,(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4114⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z5251 u100 100),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2031,Z6497,Z2031,Z2031⟩,⟨Z3318,Z7384,Z3318,Z3318⟩,Z4452⟩⟩,⟨⟨⟨Z164,Z4668,Z164,Z164⟩,⟨Z1213,(R (R Z5592 u100 100) u114 114),Z1213,Z1213⟩,⟨(R Z2289 u100 100),(R Z6867 u52 52),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3619,(R Z7785 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z361 71),(R Z5006 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1692 65),(R (R Z5681 u100 100) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),Z7027,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3827⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5150,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1914,(R Z5805 u114 114),Z1914,Z1914⟩,⟨(R u119 Z2874 119),Z7257,(R u119 Z2874 119),(R u119 Z2874 119)⟩,Z4174⟩,⟨⟨(R u82 Z999 82),Z5281,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2071,Z6716,Z2071,Z2071⟩,⟨Z3375,(R Z7472 u52 52),Z3375,Z3375⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨Z261,Z4722,Z261,Z261⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5615,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u126 Z2380 126),(R Z6893 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3674,Z7834,Z3674,Z3674⟩⟩,⟨⟨Z458,Z5054,Z458,Z458⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5700 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u119 Z2645 119),(R Z7062 u74 74),(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3862⟩,⟨⟨(R u71 Z733 71),Z5175,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1954,Z5850,Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z7285 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4230 u114 114)⟩,⟨⟨Z1047,(R Z5516 u93 93),Z1047,Z1047⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨Z3443,Z7598,Z3443,Z3443⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4580,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u94 94),(R Z5543 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,Z6809,Z2224,Z2224⟩,⟨Z3506,Z7662,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z315 7),(R Z4966 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 Z1520 62),Z5647,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 Z2433 127),Z6926,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3741⟩,⟨⟨Z609,(R Z5113 u93 93),Z609,Z609⟩,⟨(R Z1813 u100 100),Z5754,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2744 u54 54),(R (R Z7156 u52 52) u74 74),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u76 Z791 76),(R Z5235 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1995 7),Z6269,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7337,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4634,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5570 u93 93),Z1182,Z1182⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,⟨Z3585,Z7719,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z333 71),(R Z4992 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1640,(R Z5667 u100 100),Z1640,Z1640⟩,⟨(R (R Z2477 u46 46) u64 64),Z6978,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3783⟩,⟨⟨Z657,(R Z5131 u100 100),Z657,Z657⟩,⟨(R Z1844 u52 52),Z5780,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7215,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,(R Z4136 u93 93)⟩,⟨⟨(R u27 Z926 27),(R Z5255 u100 100),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2041,(R Z6593 u52 52),Z2041,Z2041⟩,⟨Z3326,(R Z7393 u52 52),Z3326,Z3326⟩,Z4460⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4684 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1223,(R Z5596 u100 100),Z1223,Z1223⟩,⟨(R Z2316 u46 46),(R Z6872 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3635,(R Z7801 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z365 71),(R Z5015 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1717,(R Z5685 u100 100),Z1717,Z1717⟩,⟨(R u57 Z2512 57),(R Z7037 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3831⟩,⟨⟨Z705,Z5158,Z705,Z705⟩,⟨Z1922,(R Z5817 u114 114),Z1922,Z1922⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z7263 u52 52),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,Z4182⟩,⟨⟨(R u82 Z1008 82),Z5296,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z2078 u100 100),Z6725,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3384,(R Z7481 u52 52),Z3384,Z3384⟩,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨Z267,Z4911,Z267,Z267⟩,⟨(R u27 (R Z1367 u25 25) 27),Z5621,(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨(R u126 Z2388 126),(R Z6897 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩,⟨⟨(R u27 Z512 27),Z5063,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1763 u114 114),(R Z5711 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7073 u74 74),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3873⟩,⟨⟨(R u71 Z742 71),(R Z5181 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1965,(R Z5860 u114 114),Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z7298,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4248⟩,⟨⟨(R Z1073 u93 93),(R (R Z5522 u93 93) u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2162 u46 46),Z6759,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3449,Z7605,Z3449,Z3449⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4594,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u7 Z1137 7),(R Z5549 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6813,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3522,Z7673,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z320 71),(R Z4972 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u27 Z1565 27),(R Z5654 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u127 Z2439 127),Z6935,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3757⟩,⟨⟨Z620,Z5118,Z620,Z620⟩,⟨Z1817,Z5759,Z1817,Z1817⟩,⟨(R (R Z2770 u113 113) u125 125),(R (R Z7165 u52 52) u74 74),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4092⟩,⟨⟨Z798,(R Z5241 u114 114),Z798,Z798⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6327,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7364,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1195,(R Z5581 u93 93),Z1195,Z1195⟩,⟨(R u76 Z2272 76),Z6857,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3594,(R Z7728 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4996 u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5672 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z7010,Z2487,Z2487⟩,Z3789⟩,⟨⟨Z669,(R Z5135 u100 100),Z669,Z669⟩,⟨Z1893,Z5789,Z1893,Z1893⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7222,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,Z4152⟩,⟨⟨(R Z968 u91 91),Z5264,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2047,(R Z6645 u52 52),Z2047,Z2047⟩,⟨Z3351,Z7439,Z3351,Z3351⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4688 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1228,Z5606,Z1228,Z1228⟩,⟨Z2323,(R Z6881 u52 52),Z2323,Z2323⟩,⟨Z3649,Z7809,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z369 71),Z5033,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1726,(R Z5690 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2524 57),(R Z7042 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3839⟩,⟨⟨(R u7 Z714 7),Z5163,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,Z5833,Z1928,Z1928⟩,⟨(R u119 Z2910 119),(R Z7270 u52 52),(R u119 Z2910 119),(R u119 Z2910 119)⟩,Z4204⟩,⟨⟨(R Z1021 u92 92),Z5310,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2082 u100 100),(R Z6733 u74 74),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3412,(R Z7576 u52 52),Z3412,Z3412⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z287,Z4918,Z287,Z287⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z5629,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨(R u126 Z2394 126),Z6902,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨(R u76 Z577 76),Z5071,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨Z2710,(R Z7077 u74 74),Z2710,Z2710⟩,Z3877⟩,⟨⟨(R u71 Z749 71),Z5190,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1971,Z5981,Z1971,Z1971⟩,⟨(R u57 (R Z2948 u25 25) 57),Z7302,(R u57 (R Z2948 u25 25) 57),(R u57 (R Z2948 u25 25) 57)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z1079,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1079,Z1079⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6767,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3465,Z7613,Z3465,Z3465⟩,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28471 ok28471)
