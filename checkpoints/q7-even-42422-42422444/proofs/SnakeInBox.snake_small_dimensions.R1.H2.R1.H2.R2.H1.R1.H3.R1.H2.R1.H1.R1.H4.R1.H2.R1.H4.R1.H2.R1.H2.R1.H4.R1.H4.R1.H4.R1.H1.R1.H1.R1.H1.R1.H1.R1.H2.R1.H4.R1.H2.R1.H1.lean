import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 999883787524096026) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452495) (lf 7969885240535582031904) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9740205138888510980100) (lf 94567328743468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768634421388) (lf 1026915279752052780) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510190665) (lf 7969876220142187741192) (lf 6510190665) (lf 6510190665)) (node (lf 136904768684216) (lf 8191327243009885143088) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 11879456909) (lf 5771788312) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1144014369366655030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424395685918) (lf 7969903243938975268876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522841)) (node (node (lf 85232590831888008332066826) (lf 102259682131996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1144024264971386952) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 7969741119849947774998) (lf 131407143526599) (lf 131407143526599)) (lf 3260741))) (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 737356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 5903588682303826657288) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479536) (lf 7453277329477995986980) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1663115) (lf 102263910137914) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 105558217064500) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777813) (lf 6272559594774731063308) (lf 1777813) (lf 1777813)) (node (lf 140204243271902) (lf 1044943977549987910) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10403111059) (lf 1144024264971190296) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 900822185156345914) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806339) (lf 7453178241490100633620) (lf 6778806339) (lf 6778806339)) (lf 3195173)) (node (node (lf 4228128799) (lf 139646433181724) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1144039658134208588) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 7453367393773962166294) (lf 7047258185) (lf 7047258185)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 9328558108) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 15435874394) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 6493929528659879837704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255098540210) (lf 972878685722574886) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647185) (lf 139647305891926) (lf 647185) (lf 647185)) (node (lf 837769598262853778) (lf 139646433148980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 6051225687487578062860) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 8781623061066245931070) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 125351037190168) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576148511) (lf 1144016568389943354) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304034852) (lf 7453232284685629177876) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178801)) (node (node (lf 14966579351) (lf 12482723892) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1144040757645852758) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 828752501724708890) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 136355146301546) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7453340383171314171946) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 11543085080) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 864791190456238134) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 828755799320117260) (lf 50033349713947) (lf 50033349713947)) (lf 3211535)) (node (node (lf 18143619768329) (lf 13422362652) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833759) (lf 9371972915721065496640) (lf 140200551833759) (lf 140200551833759)) (node (lf 56631493189671) (lf 8781559987581718446100) (lf 56631493189671) (lf 56631493189671)) (lf 3506491)) (node (node (lf 105563922088080) (lf 12214517814) (lf 105563922088080) (lf 105563922088080)) (node (lf 113812943986883) (lf 1144050653250650208) (lf 113812943986883) (lf 113812943986883)) (node (lf 892973) (lf 7969732118148251156512) (lf 892973) (lf 892973)) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 101166210785318) (lf 4899512329) (lf 4899512329)) (node (lf 1076488969238724782) (lf 8560199065293870940192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 1144008871808548908) (lf 16040468655) (lf 16040468655)) (node (lf 12396644405983100600336) (lf 8560181037701221892104) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1007675) (lf 909831590682116158) (lf 1007675) (lf 1007675))) (node (node (lf 792721505079361672) (lf 100061329932312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653868811560468630) (lf 1026920777310273590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17047478430) (lf 8191327223218675843084) (lf 17047478430) (lf 17047478430)) (lf 3277083)) (node (node (lf 102265185853578) (lf 109957605818396) (lf 102265185853578) (lf 102265185853578)) (node (lf 869299194036617376) (lf 9371999941716876279880) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941351) (lf 7231916392896497319958) (lf 135805726941351) (lf 135805726941351)) (lf 3227975))) (node (node (node (lf 1335431) (lf 102263909990424) (lf 1335431) (lf 1335431)) (node (lf 1324114368157466630) (lf 15704342604) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668906121) (lf 5534689829625983565832) (lf 128107668906121) (lf 128107668906121)) (node (lf 974899) (lf 7453340379872779288612) (lf 974899) (lf 974899))) (node (node (lf 24740957888517) (lf 1117002666804314119) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995960976) (lf 109957605818420) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106587207) (lf 7231790286609372577804) (lf 48934106587207) (lf 48934106587207)) (node (lf 1148553160883421374) (lf 999917876880851032) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14161240211) (lf 126450682920984) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 9371846811632964010042) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772459235) (lf 6272613642368306118676) (lf 15772459235) (lf 15772459235)) (lf 3211559)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 6443188310) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 7969885235038023893014) (lf 136904835915977) (lf 136904835915977)) (lf 3539287))) (node (node (node (lf 4630618117) (lf 9328754716) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 15301640288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1053955576127045770) (lf 7969669054559328321544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 7453340380972290916390) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 139647305891930) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 139646433230900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882073) (lf 6051252709085342334988) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 8191264204709729747014) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546404981246148614) (lf 128649974775832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11732696719620923932702) (lf 9371981919621785370682) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 127558718603460) (lf 7453277320681902964756) (lf 127558718603460) (lf 127558718603460)) (lf 3309873)) (node (node (lf 18143888220177) (lf 704564) (lf 18143888220177) (lf 18143888220177)) (node (lf 43435608825923) (lf 126450683084890) (lf 43435608825923) (lf 43435608825923)) (node (lf 129207851638955) (lf 7453232287984164061210) (lf 129207851638955) (lf 129207851638955)) (lf 3391845))) (node (node (node (lf 188423) (lf 704519) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 819749696624312364) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 8191264189316566958122) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 12885426200) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 900819987475267638) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 7969786150348663422988) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 48930482233365) (lf 786460) (lf 48930482233365) (lf 48930482233365)) (node (lf 9371810785588751483038) (lf 1053952271081635912) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 65427854647335) (lf 6051252714582900473878) (lf 65427854647335) (lf 65427854647335)) (lf 3244351)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 9372063008604333998182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 7453250305681208459296) (lf 1957999) (lf 1957999)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 13422395464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286921) (lf 909820591069544490) (lf 5973286921) (lf 5973286921)) (node (lf 909421) (lf 828753601907441700) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 837769595577647158) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 100060658843700) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 8781559980984648679432) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 1071961177267748926) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422724115) (lf 1026922976333217816) (lf 3422724115) (lf 3422724115)) (node (lf 16644513974) (lf 9371972910223507357750) (lf 16644513974) (lf 16644513974)) (node (lf 6510338137) (lf 828744804740546580) (lf 6510338137) (lf 6510338137)) (lf 3440925)) (node (node (lf 15944730714125) (lf 125351037075484) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 125351037190220) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 855785094336987158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443))) (node (node (node (lf 1597579) (lf 9328869400) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 786518) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258696) (lf 7010429355525432049672) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 128652189450316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 6443073588) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 8191020978444014092300) (lf 52232641470535) (lf 52232641470535)) (node (lf 3219847) (lf 1071984267011932264) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465171) (lf 6040502296) (lf 29139004465171) (lf 29139004465171)) (node (lf 104466155389082) (lf 1026922976333365306) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 7453205263087864905748) (lf 15504007363) (lf 15504007363)) (lf 3326247)) (node (node (lf 10805829787) (lf 11543347244) (lf 10805829787) (lf 10805829787)) (node (lf 11953832472922519257092) (lf 139646433181782) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093896) (lf 8560199059796312801302) (lf 136355080093896) (lf 136355080093896)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 125353654517788) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 17046683744) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167947789) (lf 6051252706886319079432) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 8191264187117543702566) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 139647305891936) (lf 1695889) (lf 1695889)) (node (lf 34638307680279) (lf 837769591349788726) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426767385) (lf 7969714092754625363980) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 8781650089261079969866) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 1144040757645852696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117051) (lf 1026926274868248640) (lf 140200686117051) (lf 140200686117051)) (node (lf 127558718357668) (lf 972878684514615316) (lf 127558718357668) (lf 127558718357668)) (lf 3473717)) (node (node (lf 35736342700049) (lf 15435874356) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687899719) (lf 1144040757645852762) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207784521898) (lf 909828290133966874) (lf 129207784521898) (lf 129207784521898)) (lf 3457383))) (node (node (node (lf 1237127) (lf 1106016) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 891813890416492552) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 7453367408067613327408) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 786456) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 100061330112566) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034719) (lf 972878683977744396) (lf 53332690034719) (lf 53332690034719)) (lf 3326229)) (node (node (lf 1269787) (lf 16643981340) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1117002666804428872) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 7305631311597431685142) (lf 128108608643271) (lf 128108608643271)) (lf 3375425)) (node (node (lf 6644097059) (lf 105565599039546) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 666609718516678668) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 7969786161343779700768) (lf 7449927759) (lf 7449927759)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 1105931) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 125357748158536) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147973) (lf 111063023394890) (lf 128106595147973) (lf 128106595147973)) (node (lf 893033) (lf 8560054952304818077732) (lf 893033) (lf 893033))) (node (node (lf 614411) (lf 100064887046198) (lf 614411) (lf 614411)) (node (lf 4362477613) (lf 102260353220660) (lf 4362477613) (lf 4362477613)) (node (lf 14564352149) (lf 5682263784414951669772) (lf 14564352149) (lf 14564352149)) (node (lf 140204310388959) (lf 1071964475802632260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 109957203165208) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 864793388808405050) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315872) (lf 5903651739295679725588) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211553)) (node (node (lf 1279038238836817932) (lf 6443155484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 126450683084876) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 1044936278686892054) (lf 7047274597) (lf 7047274597)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 229383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 16643981398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 7969660047360073564168) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 79174300680324) (lf 9328918614) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388643) (lf 6040502324) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 6493929530858903093260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 8191264200311683235902) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 128649974693912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356244535) (lf 1035930175722405946) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 6493992585651732906004) (lf 55531981545509) (lf 55531981545509)) (lf 3260715)) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 136347495694422) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 6493974574551758274586) (lf 59930564976683) (lf 59930564976683)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 1138740) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 139653278580836) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 778319) (lf 7969714090555602108424) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 882806693443436586) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 1117021359777448042) (lf 1302663) (lf 1302663)) (node (lf 65425170161687) (lf 8486340043499488362550) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 7969732107153134878732) (lf 16711885001) (lf 16711885001)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 426012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117023) (lf 1144019866924793920) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616103) (lf 7969876226739257507860) (lf 61029942616103) (lf 61029942616103)) (lf 3522871)) (node (node (lf 87046201075363972919787536) (lf 102266795671606) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 1144039658134208608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 8191264180520473935898) (lf 7315742797) (lf 7315742797)) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 15704612970) (lf 40133852209157) (lf 40133852209157)) (node (lf 96768634470564) (lf 94564040409132) (lf 96768634470564) (lf 96768634470564)) (node (lf 647245) (lf 7453340364479616499720) (lf 647245) (lf 647245)) (node (lf 136905708339416) (lf 7969903263730184568880) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 270353) (lf 16643981336) (lf 270353) (lf 270353)) (node (lf 135802505322663) (lf 1053942375476985910) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 7453340366678639755276) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 32437673615379) (lf 5771788316) (lf 32437673615379) (lf 32437673615379)) (node (lf 175926222913568) (lf 1026930672914923592) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 7453223278585886048278) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 12013838499) (lf 12482986042) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 972859991139221526) (lf 5973286983) (lf 5973286983)) (node (lf 13503584176538450182222) (lf 7453340377673756033056) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 909815093511405600) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 8560181050895361425440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9740205143286557491204) (lf 94567328825388) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702699) (lf 1035922479141011500) (lf 11879702699) (lf 11879702699)) (node (lf 630857) (lf 8560172030501967134728) (lf 630857) (lf 630857)) (node (lf 1040507) (lf 8560262124484747264048) (lf 1040507) (lf 1040507))) (node (node (lf 10805715081) (lf 6442876952) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 100062001315894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658223678075989245982) (lf 8191264172823892541452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162395)) (node (node (lf 85232590957989897477251082) (lf 900825483422728220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 9150611991234194735176) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 828755799991205910) (lf 131407143526567) (lf 131407143526567)) (lf 3342661))) (node (node (node (lf 1597573) (lf 1138712) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 786508) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906181) (lf 828739306377019400) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007735) (lf 7969786163542802956324) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 1026926274868150324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 6493920523659648335884) (lf 14564237461) (lf 14564237461)) (node (lf 140204243271870) (lf 1071965575314260038) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013723795) (lf 5771984920) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 900822185827434554) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 7969687075554907602964) (lf 7181492323) (lf 7181492323)) (lf 3227941)) (node (node (lf 6375612447) (lf 126450683084828) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1053968763756265548) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 7969876227838769135638) (lf 8121032777) (lf 8121032777)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 100064886702108) (lf 4630585349) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 15704342618) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 129206509461699) (lf 828744803935240200) (lf 129206509461699) (lf 129206509461699)) (node (lf 991349) (lf 999900283486847014) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 9328918618) (lf 253963) (lf 253963)) (node (lf 29140480991253) (lf 6443188276) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 828747003226963980) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 139646433181720) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 1053944574500405306) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474425541) (lf 7969741118750436147220) (lf 128108474425541) (lf 128108474425541)) (lf 3211569)) (node (node (lf 14966841503) (lf 12885426228) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 1144042956669141078) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962059) (lf 7453223280784909303834) (lf 131407411962059) (lf 131407411962059)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 13422362635) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 139653681234026) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7453232278088559411208) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7453367404769078444074) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 426008) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844703002698) (lf 7453250294686092181516) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244303)) (node (node (lf 48930482233367) (lf 622620) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084410014100092207262) (lf 9371981922920320254016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391780423) (lf 8191327227616722354196) (lf 65428391780423) (lf 65428391780423)) (lf 3522875)) (node (node (lf 105563922088080) (lf 12214550582) (lf 105563922088080) (lf 105563922088080)) (node (lf 127007083520195) (lf 8634112179761805312100) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693645) (lf 8191093047033168429088) (lf 7315693645) (lf 7315693645)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 12885688384) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 101166210834470) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696787118) (lf 8781559994178788212768) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 900799099506311300) (lf 1116987274916986924) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 8634112148975479734316) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7969903241739952013320) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 972881985465417790) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 100062001020952) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1035927976699232310) (lf 136902151184567) (lf 136902151184567)) (node (lf 139652943691934) (lf 5682272796012252938260) (lf 139652943691934) (lf 139652943691934)) (lf 3293467)) (node (node (lf 837756402512576650) (lf 1026930672914726940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115221553312) (lf 125351037157452) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1597575) (lf 109960491499544) (lf 1597575) (lf 1597575)) (node (lf 1324114369164140550) (lf 16643981388) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1044953874296258756) (lf 5682263782215928414216) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007715) (lf 7453367401470543560740) (lf 1007715) (lf 1007715))) (node (node (lf 42334217674757) (lf 1117002666804314123) (lf 42334217674757) (lf 42334217674757)) (node (lf 105564995944592) (lf 1026930672914726964) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 7305577262904345001996) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 1044953873154637912) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 128649974611992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 102260353368122) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 6493974571253223391252) (lf 15369789635) (lf 15369789635)) (lf 3227943)) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 125351037190230) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 8560181045397803286550) (lf 136904835899593) (lf 136904835899593)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 9328836636) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 15435874400) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167996997) (lf 8559964864919107715080) (lf 5167996997) (lf 5167996997)) (node (lf 8523817079) (lf 7453367402570055188518) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 126450683084811) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 1035953265466703924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 6493974566855176880140) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 8191327255104513048646) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 136347495694360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732696719620923899934) (lf 9371999934020294885434) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 127558718603428) (lf 7969786154746709934100) (lf 127558718603428) (lf 127558718603428)) (lf 3375413)) (node (node (lf 35736342732825) (lf 737332) (lf 35736342732825) (lf 35736342732825)) (node (lf 56629748359235) (lf 128649974775898) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857656139978) (lf 828755800259641370) (lf 130857656139978) (lf 130857656139978)) (lf 3424613))) (node (node (node (lf 319495) (lf 704523) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8633895976193365557292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7969786148149640167432) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 8781559999676346351658) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 13422362648) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 8412616117599299239990) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8560081960708442816524) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 48929945329673) (lf 15301640220) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371810785588483047582) (lf 109957203279944) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 108203214782563847118798886) (lf 6272613643467817746454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277119)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 9372063010803357253738) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960551) (lf 7231916398394055458848) (lf 7449960551) (lf 7449960551)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 13422477384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 909820591472197674) (lf 7047028745) (lf 7047028745)) (node (lf 909417) (lf 7453232293481722200100) (lf 909417) (lf 909417))) (node (node (lf 106507) (lf 100064886882358) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1035927976698888244) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 8191327221019652587528) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 891820490707484740) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570207763) (lf 1053944574500093976) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7010438369321756573716) (lf 53332690018337) (lf 53332690018337)) (lf 3490077)) (node (node (lf 18143888187405) (lf 126450682920988) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570601027) (lf 128649974726732) (lf 5570601027) (lf 5570601027)) (node (lf 9076843046387410583718) (lf 909828289865531414) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211))) (node (node (node (lf 1335443) (lf 9328918552) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 15301640278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296242312) (lf 7231790284410349322248) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 111830139851395718072385586) (lf 7453250308979743342630) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 136348770959436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 125351037075508) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907527) (lf 8559955859918876213260) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 7453367415764194721854) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 6443155480) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816283967642) (lf 1053944574500241466) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007331) (lf 7969714097152671875092) (lf 15504007331) (lf 15504007331)) (lf 3162411)) (node (node (lf 10805829783) (lf 11543429164) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 125351037239382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 8781559988681230073878) (lf 136355080077512) (lf 136355080077512)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 128652189450268) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 126459138850916) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 6493974564656153624584) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8560199068592405823526) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 1035953267949748324) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 837769592020877366) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438467608) (lf 6493992581253686394892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178765) (lf 8781695132953935151192) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 1144042956669141016) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372719) (lf 1053947873035124800) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 999900282278887444) (lf 1892455) (lf 1892455)) (lf 3506485)) (node (node (lf 53330676293657) (lf 15704342580) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151012419) (lf 1144042956669141082) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071985919098699946) (lf 999900282681540634) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1138784) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 900814488574951468) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 909828288926007304) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988130267224) (lf 7969876242132420296752) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 100062001201206) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001999) (lf 999900281742016524) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 32437673631771) (lf 17046683676) (lf 32437673631771) (lf 32437673631771)) (node (lf 1441187619047604256) (lf 1144024264971305032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643239) (lf 7453205264187376533526) (lf 128108608643239) (lf 128108608643239)) (lf 3408193)) (node (node (lf 6644129827) (lf 109963645616186) (lf 6644129827) (lf 6644129827)) (node (lf 4899528773) (lf 666609718919331852) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 909828290536620064) (lf 8523735119) (lf 8523735119)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328869383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 126457259802696) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 111063023444042) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 828759099465662500) (lf 7315726385) (lf 7315726385))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 4362477585) (lf 102260621656116) (lf 4362477585) (lf 4362477585)) (node (lf 1728709) (lf 5903624713299868942348) (lf 1728709) (lf 1728709)) (node (lf 140204310388927) (lf 909835988728627270) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 109957605818392) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 864793389479493690) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 1302559) (lf 125351037157404) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 128649974775884) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1071957876451164182) (lf 66527500755045) (lf 66527500755045)) (lf 3211601))) (node (node (node (lf 1089541) (lf 229387) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 17046683734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8191020976244990836744) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 94567664820362) (lf 125353654517846) (lf 94567664820362) (lf 94567664820362)) (node (lf 12282388627) (lf 6443155508) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 828744804203675660) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 8560199081786545356862) (lf 3318163) (lf 3318163))) (node (node (lf 10182836931262867980292) (lf 136347495612440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956091) (lf 1144016568389910586) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 7453223277486374420500) (lf 57731139018789) (lf 57731139018789)) (lf 3309867)) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 139646433230934) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 828750302701420570) (lf 61030076604459) (lf 61030076604459)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 128658296356966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 909391) (lf 6493992579054663139336) (lf 909391) (lf 909391)) (node (lf 7986798647) (lf 909828291207708714) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 229400) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 9150422830154240180278) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776136) (lf 8560027917512914272268) (lf 16644776136) (lf 16644776136)) (lf 3293453)) (node (node (lf 18143619768341) (lf 12214255644) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866551) (lf 1026926274868363328) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 7969885233938512265236) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 105563922088080) (lf 105565330604086) (lf 105563922088080) (lf 105563922088080)) (node (lf 98531217821732469624815622) (lf 1053968763756265568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 8781559990880253329434) (lf 7315742765) (lf 7315742765)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 16644137080) (lf 40133852274697) (lf 40133852274697)) (node (lf 792728653582860428) (lf 1026915279751970860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510207049) (lf 7969849198544423469064) (lf 6510207049) (lf 6510207049)) (node (lf 136905708339384) (lf 8191264192615101841456) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 401425) (lf 17046683672) (lf 401425) (lf 401425)) (node (lf 135802505322647) (lf 1144014369366573110) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 7453367388276404027404) (lf 69825364451407) (lf 69825364451407)) (lf 3293463)) (node (node (lf 50031738740763) (lf 900819985864507420) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 1035937872303882312) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 7969732112650693017622) (lf 135805324288199) (lf 135805324288199)) (lf 3178821)) (node (node (lf 15235063971) (lf 12483035194) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 765696606900404250) (lf 7047028807) (lf 7047028807)) (node (lf 140203773485287) (lf 7969849211738563002400) (lf 140203773485287) (lf 140203773485287)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 909815093914058784) (lf 5973286981) (lf 5973286981)) (node (lf 1144045712696983758) (lf 7969903254934091546656) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9740205143287027277830) (lf 94567328858156) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 1144008871808516140) (lf 11879702695) (lf 11879702695)) (node (lf 794701) (lf 7453376393276635529224) (lf 794701) (lf 794701)) (node (lf 1007723) (lf 8781623053369664536624) (lf 1007723) (lf 1007723))) (node (node (lf 11879456905) (lf 837769590141796376) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1026920777310224438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17047478478) (lf 8560199054298754662412) (lf 17047478478) (lf 17047478478)) (lf 3195163)) (node (node (lf 85232590957989897410068490) (lf 109956263641116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 8634112164368642523208) (lf 106115624272032) (lf 106115624272032)) (node (lf 127008828350631) (lf 7453250300183650320406) (lf 127008828350631) (lf 127008828350631)) (lf 3162439))) (node (node (node (lf 1138823) (lf 9328558104) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 15301640268) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 7231754255613330292744) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 24740957921293) (lf 109956263641095) (lf 24740957921293) (lf 24740957921293)) (node (lf 105564995961004) (lf 109956934729780) (lf 105564995961004) (lf 105564995961004)) (node (lf 1613973) (lf 828743704692031500) (lf 1613973) (lf 1613973)) (node (lf 140204243140798) (lf 972888582535184458) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161207443) (lf 6443073560) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 900822186498523194) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024067) (lf 8781343814799604269076) (lf 6913024067) (lf 6913024067)) (lf 3309861)) (node (node (lf 2080595991) (lf 139646433230876) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1144042956669141068) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 8560172038198548529174) (lf 136904835916005) (lf 136904835916005)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 102263909990428) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 16643981402) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 113263322349706) (lf 7010438362724686807048) (lf 113263322349706) (lf 113263322349706)) (node (lf 958565) (lf 1044936279760633894) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 128652189450330) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 139646433181748) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882121) (lf 7453178237092054122508) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 8191327254005001420868) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 125351037239320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705567) (lf 1144016568389992506) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474425509) (lf 7453250299084138692628) (lf 128108474425509) (lf 128108474425509)) (lf 3244337)) (node (node (lf 8191210140627843104918) (lf 13422362676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 1144050653250650198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 7969732114849716273178) (lf 131407411962027) (lf 131407411962027)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 13422911560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 94563100688428) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 7453250292487068925960) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7453376411968333201450) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 12214255640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 8486367065097252634678) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002650) (lf 8560054939110678544396) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260687)) (node (node (lf 48929945346057) (lf 704540) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371810785588751548590) (lf 109957605851208) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 65428391780391) (lf 828747003898052630) (lf 65428391780391) (lf 65428391780391)) (lf 3162431)) (node (node (lf 12886220944) (lf 12214599734) (lf 12886220944) (lf 12886220944)) (node (lf 127007486189767) (lf 9371981942711529554020) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 828753601639006240) (lf 7315693613) (lf 7315693613)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 909818392046288934) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712428351662) (lf 8191327234213792120864) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 109960357789828) (lf 100064886702132) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 9371999926323713490988) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 8191264170624869285896) (lf 6107619411) (lf 6107619411)) (node (lf 208915397509228) (lf 999903583229689918) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1543675923) (lf 1026920777309929496) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 1144014369366736950) (lf 12886417590) (lf 12886417590)) (node (lf 139652943691934) (lf 5903633724897170210836) (lf 139652943691934) (lf 139652943691934)) (lf 3375389)) (node (node (lf 18143888236565) (lf 1117002666804314140) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 126450683002956) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 7453277321781414592534) (lf 135805189808295) (lf 135805189808295)) (lf 3293511))) (node (node (node (lf 1204363) (lf 9328754712) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 17046683724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 5903624711100845686792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 7453376408669798318116) (lf 1007667) (lf 1007667))) (node (node (lf 42334217805837) (lf 125353654517836) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 1044957171689521246) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 136347495530520) (lf 1220629) (lf 1220629)) (node (lf 104466155454634) (lf 102260621803578) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789603) (lf 828750302298767380) (lf 15369789603) (lf 15369789603)) (lf 3260711)) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 126450683035734) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093924) (lf 7969903249436533407766) (lf 136355080093924) (lf 136355080093924)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 9328869404) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 15704342624) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996941) (lf 5903651732698609958920) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 7453376409769309945894) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 136347495694343) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1144042956669141044) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 828750301761896460) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8560262136579375169606) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 139646433230872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070832541726) (lf 8412616123096857378880) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1044961022799544484) (lf 855785094202769428) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391797)) (node (node (lf 53328528777241) (lf 786484) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834058006599) (lf 139646433230938) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857656139946) (lf 7453250302382673575962) (lf 130857656139946) (lf 130857656139946)) (lf 3457381))) (node (node (node (lf 581639) (lf 1138774) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 837764093791649836) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 855785093397463048) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 909828291610361904) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473613) (lf 622616) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 8486403093894271664182) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 855785093665898508) (lf 53332690034767) (lf 53332690034767)) (lf 3195157)) (node (node (lf 48930482233353) (lf 15435874332) (lf 48930482233353) (lf 48930482233353)) (node (lf 9371806279240076607646) (lf 109957605933128) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 108203214755541699262988326) (lf 6493974572352735019030) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309887)) (node (node (lf 3422855203) (lf 136351656640566) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278150) (lf 909801899371872264) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735147) (lf 7305703374689027883040) (lf 8523735147) (lf 8523735147)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 13422510152) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 909823889604427824) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 828755800930730020) (lf 7449944113) (lf 7449944113))) (node (node (lf 221195) (lf 100064886964278) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 900822184887795764) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 8560262102494514708488) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 909834889216999492) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 109956263641112) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 9371999931821271629878) (lf 16644571321) (lf 16644571321)) (node (lf 6510338081) (lf 7453160227091591118868) (lf 6510338081) (lf 6510338081)) (lf 3522845)) (node (node (lf 1279039888305635348) (lf 128649974611996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 139646433181772) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244363))) (node (node (node (lf 1597587) (lf 125353654517784) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 15435874390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098442) (lf 9328869462) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 126450682921012) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7453376422963449479230) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029701) (lf 125351037157400) (lf 29138736029701) (lf 29138736029701)) (node (lf 855786745484361882) (lf 1144016568389828666) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442819) (lf 8191075026037589147668) (lf 15772442819) (lf 15772442819)) (lf 3195179)) (node (node (lf 12819112095) (lf 11543511084) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512800755716) (lf 126450683084886) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925227) (lf 8191327228716233981974) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 139647305891868) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 128658162139236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647243) (lf 828750301493461000) (lf 647243) (lf 647243)) (node (lf 8523800663) (lf 7453277332776530870314) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 1053967666459263076) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 837769592691966006) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 828752500785184780) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3195149)) (node (node (lf 100065692762246) (lf 1144050653250650136) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117047) (lf 1026926274868330560) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273482279) (lf 7453340371076686266388) (lf 57731273482279) (lf 57731273482279)) (lf 3522869)) (node (node (lf 87045020344130017658339344) (lf 16643981364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687948871) (lf 1144050653250650202) (lf 56630687948871) (lf 56630687948871)) (node (lf 893035) (lf 1044936278955327514) (lf 893035) (lf 893035)) (lf 3391851))) (node (node (node (lf 1630343) (lf 15301959780) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 900814489917128748) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231113) (lf 972878683709308936) (lf 5302231113) (lf 5302231113)) (node (lf 136905775456441) (lf 7453376415266868084784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139273) (lf 15435874328) (lf 139273) (lf 139273)) (node (lf 100617327796375) (lf 1026920777310109750) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 1044936278015803404) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 32437539397651) (lf 109955995041820) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028272) (lf 109957605965896) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 7969714098252183502870) (lf 135805726957799) (lf 135805726957799)) (lf 3440961)) (node (node (lf 11208532131) (lf 12482871354) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 909809595953266710) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 972878685319921696) (lf 69826438324327) (lf 69826438324327)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 136348770959367) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 5460866824533992112136) (lf 128107668906183) (lf 128107668906183)) (node (lf 892977) (lf 7231916400593078714404) (lf 892977) (lf 892977))) (node (node (lf 1269899) (lf 1035927979182309430) (lf 1269899) (lf 1269899)) (node (lf 1369129474381414416) (lf 102261024309300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728661) (lf 6051198665889813790732) (lf 1728661) (lf 1728661)) (node (lf 140204310257855) (lf 972886383511928902) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013707411) (lf 1026930672914726936) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8412580091001303466042) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 2214846491) (lf 126450683002908) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 139646433230924) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 7453340372176197894166) (lf 8121032807) (lf 8121032807)) (lf 3244369))) (node (node (node (lf 872488965) (lf 1138716) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 786522) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 5903633718300100444168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 94567463469188) (lf 128652189450326) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7453160222693544607756) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 8781560010671462629438) (lf 3326211) (lf 3326211))) (node (node (lf 10000416900) (lf 139646433148952) (lf 10000416900) (lf 10000416900)) (node (lf 35738356211743) (lf 102261024571450) (lf 35738356211743) (lf 35738356211743)) (node (lf 107598678076773038304280644) (lf 7969732111551181389844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391789)) (node (node (lf 14966579355) (lf 139649520484396) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 1035953265466703958) (lf 15369576645) (lf 15369576645)) (node (lf 58830516477995) (lf 7453205266386399789082) (lf 58830516477995) (lf 58830516477995)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 12214951990) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 136354877866086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 972878685991010346) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 109955994845208) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 828753600296828940) (lf 52232909905947) (lf 52232909905947)) (lf 3326221)) (node (node (lf 13745439023113) (lf 12482723868) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866543) (lf 1026926274868412480) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029808365639) (lf 8560181044298291658772) (lf 61029808365639) (lf 61029808365639)) (lf 3391803)) (node (node (lf 10805821584) (lf 109963377180726) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768226848774) (lf 1144040757645852768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893029) (lf 6493992592248802672672) (lf 893029) (lf 893029)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 17046790270) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634470540) (lf 1053936877918847020) (lf 96768634470540) (lf 96768634470540)) (node (lf 647241) (lf 7305793433487435923464) (lf 647241) (lf 647241)) (node (lf 136905708208312) (lf 8560199074089963962416) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9731940489) (lf 1026915279751708696) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 100062001283126) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 7453376395475658784780) (lf 69825364418639) (lf 69825364418639)) (lf 3326231)) (node (node (lf 50031738707987) (lf 100061598367772) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 1053952271081799752) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288167) (lf 828753600967917590) (lf 135805324288167) (lf 135805324288167)) (lf 3195205)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 909811794976522266) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485263) (lf 8191210140623480274976) (lf 140203773485263) (lf 140203773485263)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 12885524544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 101166076616740) (lf 7047028805) (lf 7047028805)) (node (lf 1144045712696983726) (lf 8191264183819008819232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79174032212100) (lf 1026915282369413164) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 94564443177004) (lf 12819243183) (lf 12819243183)) (node (lf 794697) (lf 7969885227341442498568) (lf 794697) (lf 794697)) (node (lf 1007707) (lf 891817192172601406) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 900819985864507416) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1144014369366687798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966964382) (lf 8781559983183671934988) (lf 14966964382) (lf 14966964382)) (lf 3244315)) (node (node (lf 86871821664394) (lf 109956934729756) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115624206496) (lf 9371981927318366765128) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941383) (lf 828759098526138390) (lf 135805726941383) (lf 135805726941383)) (lf 3211591))) (node (node (node (lf 1204359) (lf 100064886702104) (lf 1204359) (lf 1204359)) (node (lf 1324087979878400006) (lf 15435874380) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128106595131529) (lf 7453115184498247565320) (lf 128106595131529) (lf 128106595131529)) (node (lf 974931) (lf 909828290805055524) (lf 974931) (lf 974931))) (node (node (lf 42334217707533) (lf 109960491696200) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318457409680) (lf 109957203165236) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761350267028) (lf 7010429357724455305228) (lf 118761350267028) (lf 118761350267028)) (node (lf 140203706269886) (lf 999910180299456586) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013756563) (lf 125351037075480) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 8486403096093294919738) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 6051252713483388846100) (lf 15504023779) (lf 15504023779)) (lf 3162407)) (node (node (lf 4228112411) (lf 11543150636) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1144050653250650188) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 7453376400973216923670) (lf 128108608659657) (lf 128108608659657)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 109960491499548) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380184383498) (lf 17046683738) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128656485138570) (lf 7453160220494521352200) (lf 128656485138570) (lf 128656485138570)) (node (lf 958517) (lf 1071957877524906022) (lf 958517) (lf 958517))) (node (node (lf 9961593097067841011718) (lf 136348770959450) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1387172460461703188) (lf 125351037239348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106505241) (lf 7969687071156861091852) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 126450683084824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893935570974) (lf 9371972912422530613306) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 128108474179749) (lf 828759098391920660) (lf 128108474179749) (lf 128108474179749)) (lf 3260721)) (node (node (lf 1318945) (lf 622644) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 125351037239386) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 828753601236353050) (lf 131407411765419) (lf 131407411765419)) (lf 3375461))) (node (node (node (lf 73735) (lf 1105996) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 819749695282135084) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 7969903260431649685546) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187857) (lf 12482723864) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 900819986804178998) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388194831515674) (lf 7453277316283856453644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455)) (node (node (lf 18143619751945) (lf 737308) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371810785588751548574) (lf 1026930672914759752) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61029808136231) (lf 7453178242589612261398) (lf 61029808136231) (lf 61029808136231)) (lf 3211583)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 9371999957110039068772) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 7453232291282698944544) (lf 7315497005) (lf 7315497005)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159881) (lf 909818392448942118) (lf 7047159881) (lf 7047159881)) (node (lf 9372022478413690945710) (lf 8560262115688654241824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 109960827576454) (lf 136348770959412) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 900819985864507444) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 8560199052099731406856) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 1044939579503476798) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 900822184887795736) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 8486529194683838267446) (lf 136352328261814) (lf 136352328261814)) (node (lf 139652943691934) (lf 6272568606372032331796) (lf 139652943691934) (lf 139652943691934)) (lf 3391773)) (node (node (lf 18143888236557) (lf 5771984924) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 139646433149004) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7969786155846221561878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663))) (node (node (node (lf 1335435) (lf 9328836632) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 737366) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 828743704423596040) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811059) (lf 8191327236412815376420) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 126450682920971) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 5771984948) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1071978769453793374) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 139646433067032) (lf 29138736029715) (lf 29138736029715)) (node (lf 104466155454618) (lf 102261024456762) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772475619) (lf 7010483405318030360596) (lf 15772475619) (lf 15772475619)) (lf 3309863)) (node (node (lf 6375858207) (lf 109962706092076) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 128649974726742) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 8191264178321450680342) (lf 128108541542600) (lf 128108541542600)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 9328918556) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 16643981408) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 7969903258232626429990) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 136348770959456) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 7379535399074901999670) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 7453205258689818394636) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 8191327257303536304202) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 1035953265466703896) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691405495) (lf 9371846814931498893376) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909249589412) (lf 909828289731313684) (lf 125909249589412) (lf 125909249589412)) (lf 3424565)) (node (node (lf 53330676293661) (lf 15301640244) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 1053968763756265562) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857655943338) (lf 7453277323980437848090) (lf 130857655943338) (lf 130857655943338)) (lf 3359079))) (node (node (node (lf 1122439) (lf 1138778) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 837764094731173932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 882806691161735176) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 7453340386469849055280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 139277) (lf 704536) (lf 139277) (lf 139277)) (node (lf 135802102669463) (lf 9371846809433940754486) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701915) (lf 909828289194442764) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 10330573015638421454868) (lf 15704342556) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581121) (lf 1026930672914841672) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 828750302432985110) (lf 131407277777123) (lf 131407277777123)) (lf 3350935)) (node (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 909801899774525448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735143) (lf 7453277327278972731424) (lf 8523735143) (lf 8523735143)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 13422559304) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 909823890007081008) (lf 119310502125765) (lf 119310502125765)) (node (lf 909361) (lf 7453250307880231714852) (lf 909361) (lf 909361))) (node (node (lf 352267) (lf 100064886997046) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 102259682132020) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 5534689831825006821388) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 972885284000301124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570256915) (lf 109956934729752) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 7969669061156398088212) (lf 6510288929) (lf 6510288929)) (lf 3178785)) (node (node (lf 1279039888305635340) (lf 139646433067036) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644392003) (lf 125351037239372) (lf 6644392003) (lf 6644392003)) (node (lf 1908841) (lf 999900282413105174) (lf 1908841) (lf 1908841)) (lf 3342667))) (node (node (node (lf 1597603) (lf 128652189450264) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 15704342614) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 7453151213295266594824) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 7453277330577507614758) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 6443155467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550856883) (lf 139646433067060) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 5903633720499123699724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 8781541996272953114686) (lf 3260675) (lf 3260675))) (node (node (lf 83417800140907063963435012) (lf 126450683002904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 1026922976333447226) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 14966595743) (lf 125355869110316) (lf 14966595743) (lf 14966595743)) (node (lf 13490495683) (lf 128649974775894) (lf 13490495683) (lf 13490495683)) (node (lf 61030211084363) (lf 6051252716781923729434) (lf 61030211084363) (lf 61030211084363)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 136354743648356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 647239) (lf 7453205256490795139080) (lf 647239) (lf 647239)) (node (lf 8523800631) (lf 8560081977201117233194) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 65425170161703) (lf 8412553067204515938358) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987383320) (lf 7453223273088327909388) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244301)) (node (node (lf 100066162565254) (lf 11543085084) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117039) (lf 1035933474257289280) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029942616135) (lf 7969849205141493235732) (lf 61029942616135) (lf 61029942616135)) (lf 3359031)) (node (node (lf 87046200935750735069642768) (lf 17046683700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 1035953265466703968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 7453340374375221149722) (lf 7315742821) (lf 7315742821)) (lf 3457387))) (node (node (node (lf 1122313) (lf 15436177510) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 94563771973676) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510207053) (lf 999900281473581064) (lf 6510207053) (lf 6510207053)) (node (lf 136904835801273) (lf 7969885249331675054128) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 15704342552) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1035927976699068470) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 1071957875780075532) (lf 52232909938767) (lf 52232909938767)) (lf 3227927)) (node (node (lf 50031738724379) (lf 5100699676) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 1144024264971337800) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 6493992586751244533782) (lf 131407277777095) (lf 131407277777095)) (lf 3522881)) (node (node (lf 11476967587) (lf 12482953274) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 909809596355919894) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 1044936279357980704) (lf 69826438291535) (lf 69826438291535)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 9328361496) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 704588) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 5682227753418909384712) (lf 119310502125705) (lf 119310502125705)) (node (lf 860209) (lf 7305703376888051138596) (lf 860209) (lf 860209))) (node (node (lf 1400971) (lf 1053942377691824182) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1144016568389681204) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777861) (lf 6124985642184786214924) (lf 1777861) (lf 1777861)) (node (lf 140203773386943) (lf 999907981276201030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 1117002666804314136) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 8486367067296275890234) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 828747003763834900) (lf 7181475939) (lf 7181475939)) (lf 3178789)) (node (node (lf 2214846487) (lf 139646433148956) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1053967664244621388) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 7969849206241004863510) (lf 8121032805) (lf 8121032805)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 94567328481308) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270563) (lf 15301640282) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 6051207670890045292552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 139646433148935) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 126450683002932) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 7969669056758351577100) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 8191327250706466537534) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 6443188248) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 1053944574500356154) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076773038304280612) (lf 828753600833699860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 12819095703) (lf 12214255668) (lf 12819095703) (lf 12819095703)) (node (lf 13490495621) (lf 1144039658134208598) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609002) (lf 7969714100451206758426) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 12483387450) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7969732104954111623176) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 999900283755282474) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433759) (lf 6442680344) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 864791189785149494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 48929945346069) (lf 12885426204) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833775) (lf 1144019866924875840) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 8191264177221939052564) (lf 61029808365607) (lf 61029808365607)) (lf 3440955)) (node (node (lf 12886220958) (lf 12214435894) (lf 12886220958) (lf 12886220958)) (node (lf 98531217821735768159698950) (lf 1144042956669141088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 7453223284083444187168) (lf 893005) (lf 893005)) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 819749699509993516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119165653132) (lf 94564443144236) (lf 95119165653132) (lf 95119165653132)) (node (lf 794703) (lf 7453367386077380771848) (lf 794703) (lf 794703)) (node (lf 1121531562716496056) (lf 8781560002974881234992) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805715085) (lf 109955995041816) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 1026920777310191670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 7969885229540465754124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408153)) (node (node (lf 85231410240267290920763402) (lf 900822184887795740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 1117002666804510792) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 7453232285785140805654) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 909811795379175450) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 7453376406470775062560) (lf 140203773485231) (lf 140203773485231)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p32269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e3b7878ea0e70dec15450718fd61dfc1da47278e4e031a837c05b04ea41b60fb8218a0d71b840634fb98636031c7dc817ea0d341041bc5067a02207527e4c1f51f91419603380e9015e01fc831d00f0dad418608a814484870c6c121505f891a13ac2724f9380e63e4a829c0df20a5417604b8242a05b190c816505b877a15223aec8030eb941663758138a0af3f6c38d50558fb21ce2829c0cd05514146080903ca09f041c154504d8f3e1dbc36e43e787320f9a825c0af20931cec3dd86daa08f040413b82a2a08b0a1415450438136040413b8ffca0831fc43ba503f8f761ae281ec277054d40ee1428232a07319bc81bc68d0fde200c40050358cee0c4206cc0cd01b23f7a819c071206304640aa4f93850a3e4a817cf5f0a3140b6325866e8f67200c3d9502b9fb61cda3f8c7f30fe140a637380c69e8f191c15882c68e671ccc7a3829c9ff307bc3b8cff91f391d6e1ba87710eb51a5e32a84f50d2d409e15882c4a04b06ec1b64f7581fe3e5a406c80f101a3dd235fc0fd0d7d408e068860aa04301c40df82e902a1407e1be810303b54076122901b818e3edc39a50198ff61cca80bc0fd010d3d5602a8f54a02b07bc2b3822ca0271fac39550118e36403e3f586caa00701ac801500d82c20752805c069018e3f640a65009901e1d6a803c647058a3dfc337500580a60222801c03f00f91b563fe86d49def18cc3468ef70fc5400636286969fff3b9c3e34fa58c663e943e34ffd80b602da7fdc09700d607bc7f48ff9848a1ca47fbc7fd0e693f5e7eb872a9feb01ac7f44fd3833a063c06380b10e4f1b7c3fd86d28d7f026c02880b68d771e3c06386bf0dd11ab6393872f0d5a1aec363878d1fa53fce37180c68d6b031c36f86e30d5a1ad436387891fa73f4c0404ff1871e031c1ec86e31fdf1fac3c44fed8e4e3fa27f5c72f0f761e327f4c1ef04513f9e1ca84b507bd3f9603e800502893f8e057829d0daa3f863fe87429fbf014c0434fdd9fb2031a7eacfd5018d3f6e3f586f69fb31bdc7ebc7eb0dc53f563728f3702891d2635d87489fa700241ec4fd180b608627cbc09b1f2d3f3e3fd86f28d6301a43584fcd80d2010407881611f9701f47ccc0c71f321b1a7e4c29100e60b9c1194fc78fb21c227e2c36f03a93ea67d487269f8706940a24fc18ff61c9a7dfc7fd0e093ef60fb825c9f771fec3c24fb98e0a3ede3fe86e09f6b0dbc22981d5018e3ece7cc8716831302740c44fb1819a0a8a358c115018e1b7c37086e30d5a1ac435a87170e0a1bdc0eb818109d6051a7d7c11902a11be637c87d90e593eb60a2807d1f571bcc7d4c7fb0d8d3e9e3fe86ec9f4b203c3f14223813e088a794c0a11e513e8e35d872e9f43014404347d59022200c3ea4f9f8e5e031c35d86e684470a3412c421b84360084111418b813a062a7cec1ef044d062e090818a9f370a7406387411f331fec36f4f9780b202da7cac07305223e4e0fa82329f2301bc04647df8c421b0636087de950b193c5424ee99dd219b27c7c07507320faa7c6c023006e08627c5c6950d8b203436287ff8ffe1a32775c103010d1d6604e818a86cf192c775436586ce037c1b246c38d861d627b9cf730eb53e260ff82010c813e1e26c8f858b5219e27c1c1cd0a313e060bb81949eeb192c7ba4f7f8fde1d36401874c9efb198c185867c9ef73cb401c47718d8a1dc27bcc6570d2d1d5e40787569eef073c1bb4f758d061a5a7b9c80f0e953cbe163874f8d1a3cbc3a746718c8619c23d8c14305b91c363d8880f0e193dc632f86a29edf203c3d84f6d8f62203c3f647a1901e1e827b5c32f06620af412b47118e223da63f9874e9ecf081414782569ecb19742618f63828612e214dc28d04a9074614d81d106f13d8614582569ebf1fc43f987c09ebb0cbc199809f03ee0a3412b4f5b88de3c7a7acc351065d3d5e0378105010d3d56037842901193d4e0ef81dd036a0e0a7a8c11d02793c061d08f009e9f028423483a108913d3608c813c9e973cfc1fd8c869e9304f4019821e9e8f1fec3a04f45819a03442834f4388de070428347658ff61d927a0c0d101c2077279fc40f07f2322279ec07507cd0226037810301113cee00480050002115c1fc84af07ae051c79cc78b1e6f1f6437c4f3587d23cce2b8857b0c81037606b80dd0071150632285411e631a343e58f2f8fe62012796c1f903f61902795c07508d20f9a794c46b08913c9e03a86790cc20fba792c1031e4706cc0ed4f2188e6039278fc1b70a0d19fe330867e9e3b040c78dc1b303b93c660818f1780de021a0f2c10300de109404441df83ca03340ef4f158cbe19f2789c2a901be0782788c5b31e1f16bc786c6610cf93c2e037810501153c26037842701153c1e0838f0587020aa2781c2890c193c060508469088914260db81dc8a0b142407085049dff1a341ba880110061dca77ec651099e19c277dc6870876176477cc4e30d1a1ec477bc80f0ffd3bd614782589de707f412a4ef18c8619bc29f8eef8fde1f2640187c889cf1a1c21d84e69ddb162c76d4eeb8cde1a54774c7ed1dcf203c4064ee58c86193c26486709dc704a40c34ee18c8619443384edf8926125401c4edd8d120ad419c831e9db707f4145823a9db31a1c275848d09c53b5e76b8ae709962bf276bc4c1098a2ba276ac2990bc209ba336c6430cd9) (ReplayFast.packedGroup 6 0xfbc6ce45f380b2137604d80ff01710fbe0d280f303de025403584dd1bf205841f7847d848a1cdc39a87eb0ffa1b2c370847d01090fbe04d825f04c238a402d80bc87cf01ac1f383ef0d8e154c3fd8fec87cf01f4042804307e20f9c75944dd81e607bc04a80ff09ba05746aa8f9704be091439a87fd0e86441414e44dd822a069407981ef012a01ac26e8ffb048a154c39b87350fd61ff436586f70dc2400c03e8085028e031c6aa803b07e20f34229813d1d6a009c01a83e889bb03fc16cc09b04be09847fe8e2885a3025488941f38eda17cc71b8e3318c637246bf80970636019c07981a7022a1bcc16c82d10e1206140bf90d31bce05841b8818d1a8207cc72884dd0e6a1ff43b38c0d86921a3c28244dd80b2025c124824703ce07ac12f82191c2507ce08a8097181a303c26e8fd10492091c0f99096a1a703cc033809701fe3fe439a87fd0dc2434c0638e5108a63c7a869c7350ffa1d9c37091069ff3025c04d8249048e07ac12f8ffd1c253f4639b87350fd61ff437b86e12232051a384c31b012e1c243ec87390492091c0f381eb04be3f4470946f3822a069c07980670636025c7fc818521ce394437981611bce03fc28446f3834e03cc033831b20c21bcc3fd86c700ce025c7f287bb0e76434c12450e7a112402c0a684fb0df643fc1a6508989f213dc844834c9ff3019c04b87070e121fac3ec86f70e724184123816102ba097c6f38f751a8117ce3b6809b00d63fe416a8d671b1a311c6c28095034e03cc18d81ef04921cdc39a87eb0ffa1cac37087430ece08a4063855308a6439c6d791151ae60dc41a4829d0be61a3c12f82611b6635e4306805b019e02da88ac1a701fe06dc88a912186de076a88ac1b722170d24285c68f0a153fe60358ff9189e373c6e68d6701e6025c0f781ab211a3e747d68dbd0e5605743f58d210e6e3dd412f82449ff301ac04a910b034e026c72a8d8518ca42340798de91f5a03fc0ae8d4500b202e23b6d1150eda3fe471b8e3318c6372466f80970636019c07981a704c6091c39a873b0ffa1eec37086db018e11e485b510781e6019c06384fb069244161b781de9ff30b548828d668edb3fe488a9107012a069c3b68e371c66318c6bf8cdf0636019c13182470e6e1cd43f587fd0dee1d9c830909102c20dbc88fc1df1bcd1db60d3809500d61db46348e551b1a339c18d81ef022a03a401e82490e6e1cd43f587fd0d661cac370801b045a031c88ec38d07a6154c2298e75223701d41f7476d80d602543b6910b863607bc884c2490e6e1fac3958f9c8edb069c6c28c65211a03cc6f4876d034e44223b6c1a7012a0dbc3b68e69036e442c28351179fb61da23b6c11500d6069c04a911706961da43b687eb0f761bdc373814d223313dc063511789f613e485d51159c9239bc6eb8e6118f2367467c806b012a07bc07981a5007a098c881d10304893fe66e48dcf198a3734035809304c63fe2883d10713c5444e0c29111a0aa0922887c67709b544360db850ca21701ac229846f08e63f5c73285671cd5442684681df1bd1441e8838dc905aa359a883c095034e441471b8e331afe337c18d811504c606141239055a0aa1c22882c1a7012a01ac16a8d8d188e361465e80f3063607bc01e824922071cdc39a87eb0ffa1b2c370808108fb11f406351019fca43fe3dd876ca1fb01ac0d390911f3a1cac3f58768a1f738fc87cc2d51b251e5e3b78796a1ef01547ab47038ff61c0a87ac7eb0e461cac1098599045140fe00d903f0e5d43ce08082a8a1e30a1415350ef83660392876c0cd01a2143a80dd01b04913bd604f8ef4a1d701bc02a808aa1d3138477b50e781f6116406350e580a23c62372c6e5018d438e02a8f18a10301ac84050e18842022a77dc48d1df5437e39380b2a1bb054400f8eeaa13b0a2415446e380ce031c03386e30fd61bdc84e8144a1b73eec36350d980ce026435d90aea1af097c14e50d5a0ae076284fc395213d434e003807c9faf3f5c06347938ffa1e4a868c09f05060392867c10101c9433603380c70dbe1fec3638081000e3e7a865c10703b943260bb881e9fb3031c7ec81468f13031c36f86e30ff61fac363878900fe00241eb444981421122863c073050a0392862c4090911430e042901103b142ee0d380952175430606890bf81c60a9a85ec2d51f5942ee08a82d5201542e6124801502fd42de01e80b2a16b034415450b3a01e1cda857c45500ce0e5485750b180ce42be1fe83d8a15742ac06350ad851e182a855c6e3201e0202374c6e9018d42a6348834ca14f097c15350a580ce05840a350a3819a037c15350a186de0a8a84fc5bb088142761668232a137403c3ce509988061ad603386b4a12f099477b50958dbe031a7cfcf9f04511e163c287fb0ef60ec2844d089018d0c3e33b830e8fcb200c3f28632a127019c020807ca1230c6c1a3508fa01e1d12846c16101e23eb2845c19b019a037c348834b06de0aa27d6c0671fca1eec3978227002a001c7d64fe580ce1b3c37d8fe49faf3f5c11550898dca1dae3ec876a9f67031c7d981d8a10f037c154508584be0a8a841c2770555420608a81a5012e0c6c16a817f20c23f6c3834fb78036031c7db86aea0ff1eec39d4fbd813e3ef283ec11920f141ee0388154a0f301c40e081528eff1fac3bf507783ee09f283ac1192041)) (q (ReplayFast.packedGroup 6 0x2024346480190021a323f4c8070d191f9e402868c8c671fa431947e38fce18ca35ec7e30c65006e35e801a8d731ae400d46b78d6e006a359c6b300351abe357801a8d571aac00d4f9d81e2019c8334f878636069c1a34f6780ce06740798167007e06348334f6180d63e727a8c11500d23f0a795c05f02793bce0ce8fe89ddb01cc81d4eeb8c8e409a771c68720bd1a5e34186969db706d480f4eb38cc23e1a3b6c09f1ecd1cee04f8f608537027c14d473580be3d42399c0631e1111160508444817b026c05e472b80e63bb2119c0730465111e0508446847701cc11d423780e608da11ac073046908e6039823884bb027c12e4255813e095212bc09f04ad096604f82588e17027c779425b813e096a1f4c07507d105660388158811f01bc04740b7813602da05dc09b0175054e0388152811701bc04546e1813a3b8a0c3c09d030d0fae03a83ea87db01d41f641f387423caa0f2c0551e15031e02b81e4811b01cc76d408783e6021c7248e6f1bae3984035809503de435c6fc819d01ee1c2c67c8263031e091439a873b0ffa1eec37086db018e02bc01d803d0092023463c470b9cde435c6fc8dd71d6631e437690331aa91bde39982448ddb03dc0878167031a00fc80183cb8d921ff4376813882ab01c43b6408783e6021c1e581551b9e38dc72a8ce7012a069c18d81ef04921cec3dd870b1dd644548184155a1ae05546e48cc51b9a36f4049826303de44220aac1a70dee05543958c64a0cf419c03e415580e207bc85c81548def02547198c631bce337c18d80f3031e00f413186f6a24f097c10c5113986e064461350c383663ebe0388fae879707cc1e58dcf1c6e395404a81a7063607bc124873b0f761c2c0a890319bde3fa48198d489fd30254087818d02fd054603881b302a2007c26e43cb810e07cc1e58dcd1c6631940d390d70e5737a41b8872b206635123a1c5170822430a39fc4a31cc51cae0798167031a419c80146df8ea21f8439f43cb810e07cc8898071224e0f2c6278dbd0d9640c469046cb86e20684079806b012e059c80186c70d961fec3f586df0e36031c2f8c47f03b10f2e03883cb206217c21e5c09703de0c6c12487350ffa1b8439b87eb0e561b2c35981a700d6043c7f0818d18ae03cc01f80c71fd2006c04084530aa60e341e583f107d237fa2f8c09703de0c6c12487350ffa1d9c37087370fd61cac0d3806b00e230dc69880f306e2031c7f4834908a6154c2f8868f1ac2183406780df0e860542893c07118c637246f380f3034e0c6c1b8912520623502892c167031a448e38281d4a24303cc801511383e6435e0d9815780e2055a3a1c01f0636025c04d82490e6a1ff405b874321ad021e0f98071010e373c71b8e55012a069c18d81ef04921cec3dd870b1d66339c77591151bde063c7f0810f2226352288ac07103660542775c095021604640bf81911a91021e0f98eeb010e373404a904b1bd203dc1b88eb319c6063c88a91198076015470b826b1fc5445603891110232444e06c8150a22301ac6718d451bd237340c780f70e5e399c0b488daa1eb01ac87a8736810f025c0f7904b1d66021c6628dbd04c6442612287350ffa1d0c84850b9821604647f09061a0c2063c0c68caca0c3333c0c88d30810f025c0f7831b04921cd43fe87670dc21cdc3f5872b034e01ac03882290aa642e41318261199e335c07b837100aa031c1a485ef010e114c34790611a0d42e604b831b04921cd43fe87432122333c07690dd032242e40298d30a1bb025c18d82490e761eec36d8fe1000a02ba85ccccf03223d34698509181ee0dc414e504b80e206cc86e5017848a1cd43fe874322420a72802c26304c2335a7f0c097034e0c6c888817e9dd738cc6e48097034e0c6c78e8de701ee3acc66f8263031e091c39d87bb0db61c2c8844705812e1c7438c87d90ffa1ce438290b89d67014403890168ee33f8439a46f7a096091a0f9c1f30dee39247378dd71cc236740358095034a07bc3b88df901ee0fbc67c8263031e091439a873b0ffa1eec37086db018e02bc01d8049011b3acc037808d0836115c75a477183de04540d2809500d6439467c80ed04c6091439a87fd0dc2031c3b88ebba1c638a23b8c09503de098c122873b0f761b6c39b87eb0e461acc076806b008e3fec057801b042606441e985991aaa3ad475d842120091db60288eea8def1db46e78e371caa363404a81a70636045403581ef05aa092416887370e6a1cec3f587fd0f761bdc3b3870b0e120534848834d02fe0dbc0e584f91bde39ec08181b703b51db61f7876d00d61dc46e68d8519c602540d382d501da11e470b805521c637a41b8818f0dcf1b9c0b191079cce1cbe04a806f011a109420f8e631cca114402484571fa51b9e0d3870920ae075223cc0ed00d607a41358047044e1cbc3dd86e70db6031c23c80b28ee3025c0f787711ace32f418d82490e6a1ff43a191071b254426057800502fd441e13180ed21a70a7484bc36f06194186067860c9fdb0c346f9477185aa07bc04b806b1fda331413187709ffb3c6402a8dc29fdb0b54607c1ef012e01ac18d91088edb01bc7198dc91afe337c04b81a70636045413182470e761eec385817f031e06446f38d4102063f7a384c1a700d60b5483043ef80a203f405cc09b017107ce3b681f31c9239bc6eb8e6118f2) (ReplayFast.packedGroup 6 0x379c07b8cdf04c643647098087216e41d46bf88db02c6393c7aa861f1ca5436602381eb218b02bc8248244a16f337c1318de701ee021c6a080451fc6236c1b7815b1afe42c6174830ca14b025c13081eb0ded42368468086a13f1b5c3778138a12b0ba40ab508d9c7e419e1be81dea0771a341cfc77706ed0e761cf839d0c8140560d487909cdf3f947a8907f1e6e0914366800700f91bce03e8fab1ea11b2e1be80ff027706d40ed4087810e1bcc09d8dcf0d963952607c6c50d251b2e73781ef06360b3480a447982060f360298f1685b30644183413b85b21bcc043813b181e39846718de906e237340c784791c2e0b341e68c650ff63d9c3658d84879b338c6f483711b9a063c076809522320f346c291110dcf046406c815288f303b4023826b1fc50f360c7809501da0dc488c806b0dcd04ee04386f3181e373416c8ce3079a398416684790276319223acf99224104ee01e80ed034e0254035813b0e523e8c36a86cf205202048338e17207611d40585067807a03b47d186cf01021ca436a826b20cb120c3f5413b8366069c1668227045600540f48e17207604ec6a290278232054a09dc03d01da02546088c1300d6409c83586d51f4e3efc09d5027807a03b46088c13204e1b1c36487030daa3e9c09dc17f015e09b43f38f691dd604ea82fc41d07d9409e8138080a0770644365cf2b1a8911e623c90e31c2d11e607681e904d6089c7e08741053a0dbc79243cd9cc20bfc6c282cd01da069c04a811508f231947d6815d1a8a00f41e681e91c2e017c0b28e6703ce449c882803d01da0a743a2900f2076077a1e6c06b044e1cb47d18f370d9e40a40a6845301021ae41f883cd071a1b2a23cd0e308f2385a795c1191e55303e37981ef05b2021c1668c0f198a098c800c2450e6e404c7b04c0f83de400412482450636098c67c42d98de6021c16682d91cde373c6078e54a02b0924800c7372026089a24cc1611ea10b661f786f3010e0b646e68e6118ca02540d390151bd20dc47b38d45059a1fec6c2811900b239841b880f3013601ac800816d1cce396c83c8e6920be089c0f381e91c2e126473284631f36097c3f0505f9f4611648145001859a1fec6c2905f044e07a4800505f859a1fec6c280f31f461b3c8499001a002385a80ace61034e025416685f31a8a043c80a81e909ba385a81dc08106160fc426d50318cee16c2813c4530aa60fc41e783ed1cc9407e01f810f0796448280ac5f31a8a00fc079806b044e1ca47d186cf2052114c04086af07e20e341e486cb9e7a399216cc6f307de021c16681ef05b21b2c63c8dd71bf21fec3768f611b3a35543948ff7048a09848008e288933046403882ef05ca12643208f2d074a00e2801c2491fee1d9a365c1ef059a3d843948ff70492091418d8261189e36f46e186cb0ff634846b390018232016c09e42d983de0b3407f90011ec21ca47fb82d904894006166900089bb016c26e500181fe07bc7b087291fee0924122831b04be09846e18feb80b602da183c10f1fc10bfe17f8639060d3f9e7f583d88de7021c1668dc91c9238cc71b831b0de6337c13182470e721dac7c3836f06e2447a379cdc91c92069c719831b1c6e021c16683ef18c603cc3798de706e20d1c7f387671a823fdc02c82471ff3097c05e46f39b921bcc6bf81b3034e0c6c07f81db1ff20dbc39c876b068d1b8e03986e29fd306bc8734fe7833a44927e8c1ad1fa11ac60d486b08e87019c3a14fe381263f8a7efc09321bd3e7e0358f9e9faf01ac7eb4fd38d0640027e6c0eb1fa53cd603a8f349f87117486c46ad80da1ab27d0c19f1f99090e04b82429ef303d48624f4b8132427a7a4c06d20293cfe22f8fe6901f024c83243678d060d9a405c5971e95202602f8f48900f041c789480380ea4382400c1051f411ff60cf90a48ff7067c84647f388ae42c23f5c093216d1f8602f82188fb71a0c7bc47d988223cfa040c067010101f6033807c8107019c041407f80ce01fa042c0670109170634285c08b7f1a142df44e38d0e138a0bfc09502fd089e03582268167024c0594245812e09120c0c0950301061604a818487b701b41ed43d980da0f62057c093015d10fe04c843e87af01b41eb43df80da0f7a1eec06d07b9060e04a8182845b01ac116422980d608a2115c06b04550536034814c828f01a40a3414980d205220a5c069029505160348144887b026421e40b1812602c205ac09301690b2632382c8858f191c16342cb8c8e0b2a162c6470589092604b824888830264220466f8c8619ba349c6830d250c7e344831e89cb1a1c27243238d120c8a190c689064119ce32186728d2b1a0c34a4247812e091a29ec6450a7914fe322853e8faf01c47ef47a58fe61e923e5c7f30f951f1640188008e7b200c39e470f90061c3a359c7eb0d651c8e3f587228ddf1fac37747918ff64252355c7fb0d551de63fd87908eef1de43bb47638ef21d8a3aac7790ea91c563bc87148e031de438047c38f8a1f0a3dbc7c50f6d1e9e3e287a68e271f1438947d38fc21f5a3e8c7e10fa11f363f087cc8d7b203c35e47cf901e1f4a3dec80f0f9d1dbe3b787bc8f5f1dbc3d7479f8ede1e7a3c1c76f0f051eee3dd87da8e4b1eec39247b98fb21ee23d6c7d90f591c763ec871c8d5f1ff4357477d8ffa1df2390c7fd0e411a36405868c900b))) (q (q (ReplayFast.packedGroup 6 0x16483a8d6702c2067c7fc847c84cb07bc19b816722421b1c7e09019044e09141248265056a0c841b2d0090ffd016e41080ff20ae449c043805b06c917c636386cd0f221d1438e836f0be11d0e3a1841106de02143a286c69b430e6479e405b81ce07bc02d907521a605b40b08dad09463684021861f081202046d886c70cee3f0489c8310a1a7016c869901ea20700dc1e2405b819a016c0b38161212a34523f2c7910dd21b1c3c7914680b7067407381ef00d61f9423e825f00b602f282bc3931b79407e0ce91569043449c0f7806b07de021c82b80f71042313c80f8d2100b241d46b38161033e44da80fc1ef02ce44847f686c71b86406402d901e9043415c893808706ca208400f805900b640843f2816702c23452410c19d01ee07bc035882120ea44f40b09103202e35e2881c09704c20104881513d833a44f48abc0f703de01ac23e5137a27a11f604b847c904344dc41051478102301600483d69043067407b81ef012e026c410901f00d61cdc7fb900f20d6448460247e59fda1f940c68d3aa26f059c0b0911f1a29415e0438393228e36f2289c513095a075c82b8146a24f39bc6e450f588b243d40e18e7aa24b12d40a650f588a6116c07282951cfd42de2ac855b1cfe44dc73a506788b2419c0e18e68a0cf114c22d80e5052a39aa832c2950c190d961c98e6f010e0d9483280cd01a203f407b819d03de01ac04b9067205241fc8698244a0cf116422d8c8d225a3242832c0871cde0e4c1b2906501ee067402c809b03de01ac04b9067205241fc80f506788a6116422b845b191a321464881c300ea449a832c0591e2d3fee0e18506980b114c22c845b1abe35840e1912686cb06740f78365019a03f461b818d021e415418b8c0502b63fea602c0cd019e03dc0ce806b012e30141b1836d06de075438b87910c2e317622c8c910d3e3232602c2cd05d244a46234c03859a42da1b2c36507de30dc0ad911f188d0d960f78365048a098412f83ef18b90d9607b819d03de01ac04b87370e723fdc8098fc70e3a41ac11382cd07de30dc0c6810f1de6075c0c081d5062e13b41b78365191a1a7c2e788f68a4b0e6488d43939cde07bc04b8087066e1494079839320ca300c6028ccf04c6091437b907f0db61fac2ef903aa0cb0e4c2928e6f010e03cc0f7906719de098c01e82450e6e41fc80786db1c1341940404c1b80fa00f4677474583de3f0480c822704920b3418b83628e6b154c88d8cfc872714940798e6f00d6025c04383930e6a306c6988df320ea43d46b980cd01a206940b28e051c120b347b08fa3205211643a24e098c3e40d470450f58726021c73785250e6a306c69890751ae60594702805903de43d416691251ec143d602c80f303de025c05b901704be377c12286f7008243d41b7830f1c11306e0ae8d73223e37ca39ac3930a4a39bc0438c1b1be641d46b99129059a1cd28aac55322351cd67f68ddf202e033c06687348e8b116c703912d1c151cd607990970e6a097c19990b70e8941560bf90550491454e18b817ea02f016c05c4c1b872614947f68ddf00b603cc73781ef00d6025c0438d31021e448401f86c70d923f0480c8fa7044e091412482cd04be04e418b8173016e1e4406780cd06da137622d84591c161a7c70343938a4a03cc73781ef012e021c0da80ff0d96405c07983371a9e043c60c8c1b0726137471351519e5a08828a7d00f010145361cc83e8a24b1ca47fb901fa27a09127f6c0f304c242ca3f2c7e504c2407c69d4feb8d7a1d2a3f2c0f303de42cc1228d3b0e6e403c89045259cde07bc04b80871fd61494667826301da3fb2292c52501da309c67781ef06fa438c80282450e6e404c3f2452583de025c8928c2704c614928a5c0551e2d452634f8368a28f06d41be81e29ff7425462347e5844e1c8e166830c8a4b091437b873706de404c11382cd061a31ca1c9c1ef00d6025c13090a500963fec12290f50e6e1c8c80986b30426084411385250bba0abc32d83770ee61f243f283930a7945162ad838f207e3fd28a1c55b08ae3e7a8a0c55b227f0e3c1ec513d84be02da89dc37d06193fb612286f70e6e0dbc8098227059a3fb2899cccf20c244cc6985125a1c6449289cc2cd044d44de14a913588e20392892c3371db607bc8928097214a1bdc1318cd6a267011405750179eea097c80b4feb9fd60fbc62b5131843207ec2e8512f88b2381a7f5c08707de1b2c6394c5d9fd63172896c69f0a1944ae34f829506d544a67b086f91ea1449e14a80e4a24b0ddc60c8c1b0ee618743e246338f4e18ca82cc10f20b1447e1749119837e055a36cc115033a1b5c36986d91fb61c0c38e814502fe075416690e1862e42de1b78362a11b3dbc27684e29cdf42346f380f7010e42dc6318e6f19be098c0c7803d015e1b5c71f900f21c201f46a0816120ea35fa737ce6f1c7d444680780848e8b025c14e86f70e8a001c807807ca21306740c6803f1f3939be8708d4120ea39bc6bf51058a8e0e641e24e6f9cde434e12f90969c9f10442518e4ea12f016405e4e6f833a03dc0b08e6f059a025c869807d000e425c37b50d3833a03dc0b08e6f059a1b3c3a490d2a1cf41fc12250b383d6010412290b300f9438607b818d02ce043c01f90df879601f285bd08d1bce0fbc66f818f216e38fa7f1c263012e3f8c00386f6a16f) (ReplayFast.packedGroup 6 0x406460180150491300e18d81a702fd20866e4805b0e6a20846018de6982b0adc1994c0399be03ac0c78c031c651d0e1bd874298071bdc87b8e12904338fc23c8d4119be0414719838121c6384c0f582d91c921d0e14382a88e6b021c02d472f8ba207ec294821e8727070c1c947238c1a182c38cc52f0ba11bb60ea8c031ea11bae28b84888d97067489145f3871e0f5a043c06f1001016e02d80871cd917c61668f6089ef1b5438c408780b6021c72d4475807a063c7ce426d88e609b21eac46f22350e4e14a8f2086eb11bc1f642658a521742043c05b1ba209940f7808704c6091483f80ed012e01ac02d8393033a063c70490290d9600ec0248c731d2a115c74d841b1f21021e02d8dd100b633bc1c9826500b6021c1f78c7306ea059c0b08d4f1b2606fc813437586ea067407b83d5019e03343a18ea508ea01f402184a31d2911d607b809700d617c21eac37500b244f21e4c46f1e790dd63768d4e84db1a7c832405b810e016c1368e371b9e3954673809507aa37bc0ce80eb09ee31a42f9803d06ea352483a84751b190dd60f7818f0d9609a401e85f301d61bdc0ce809500d6305c60a8337021e415418e83750d561e441c684530db201fc1f883c90dd51b6607586cd0e3a3bfc0ea44f799ce38dc6e78def031e03ac37b8e21012a01ac02a84f720ea36347c886d902c639e4212841f1ce239d402487228db3015478b80cf1f220364075818f033a1b6439780491ce2109420d8e791e7639d2397c0af0162097c228821b077a39c227bcce71c6e373c6f7818f01d61bdc7108055012a01ac6a4804509ee05a47c88e79084a107c7388e750e47114422b8fcc89ef38dc0ce81ef021e415418e809500d60cdc1ba8fcf0e061e440c0872309ee051c88c8d8c89ef114c27b8e7b0386143c34f845b1cfd1c8e16682e9028a363237bc26721b10f5672a8dcf19ce06d41be8edb18d203a401e83d51a9241d46c681a51042059473c84a31ce21bdc73e867706291bde20680810d8e3f043a28ff501aa036c06790b687ab06d41ea815d212a3632365c03d01d243121eac191021e00f407490de84db016c04382650d9609b46e68cc503de098c12287372026025c07b87230ded09b639783d519c609b40b381611a8a41d46c2426d807a063c6088c13033a03dc19b8f9d00fa1b1c36487030daa3e9c057826d0d1a1d8c39a8d4520ea361408a87fb1dba05fa39ac10f1de604dc158831e87ab07bc1ea803d1c110f560ce809501ee1bb46569075197a04540b08fed19ae0f540218cfb0e6a151c10d825f203d1cd630f8d0487ab05840f7806b00fa1b1c7e78fc10f221aac3fe8ff508a60e341ea87348e5f03dc0358c7f19c63194680872f1b0a41d48108d45003e05a4883472f82b6058c6a28e6700a61cba7b3ceeb1ee60c7a732c4510161340663f8ff919c531fe73290350076001463f90051ece340465e81691fc741d46564c7fa06a056c0b18fe3184e30dc6458049094631fa7f1c163000a00ec6808f67831e03dc13181ef048a1cdc8098fe30e473d841b787229a0334040f7819d012a03dc7b38cd71eaa3e44682841f228633f281ac1ef1c12309c81a911f1979415e2128f90a06b07bc704815b195a014c0b18d01022a02540358f6719ae3d547c88d05084a107c67d914519f93d9e0f7819d01ee0984852824506de072c39b90551e2e404c18b80cf019a3d8416683629ccb3d9c7325005984e311c0229075186d39967329075197a3fe60c788da9ecf3d9c01d9129059a07bc04a80f71ff209ec80288e09ecf44a416681ef012a03dc7048c271cca07bc0298f6719ae3fe618688f706de1bdc12f91309ecf0824130827b11c1382607b818f1c1139960e3906111b5382613190c48d97099402d80870d9637346628dbd03de098c07682450e6e41fc80786db1db6313c01e8e088d970994035805b010e0e4c6718de901da06d476d8c650d96399484a8d849ccb02540d2815d02ca35147338ce3007a3994737c7910d8e020439fc4090e7d39960da845308b61164735912d1cd11b2e76d8c6506fa03b436590b11b091b2e01e807d0d8e0df40da809500d606943798791059a1b2a6d8c19102711b2e22d84591cd644ac73442659b9239bc719405b810e0fbc02d8e371b9e395463486cb1bde17cc13246eb9e7a39d21bac6eb0e2e04dc0ea82c50e9a1dcc1ba4821812a11d608a84748be7059c0b08d4920ea3632132c0f1033a026c2f98d8d037e41d46a4803f01e2067404a910900fa0dbc3638265019e1d122f9c115012a44a41668475008639c42f986c7010a104c2088e7d206a39e22f9c06b1f821e447fa845308ae154c2928e7488eb07bc035807d0d8e3f043c886ab223a3fd2132c0f500d601f436387450f22036c87a405b87de021c02d8e3318ca01ac07984751a8a41d46c285f31bd21fec16690751b0a37340d28059012a026c410826508b6116406780cd1cd639a434f836d06660afc09e482182c21e44363807d010a010c2088e630946399a23ac0f31b9a0254035809b08ea37a40ce81671ece44841b786c70e061e44779826508b6116418b80cf019a39ac8a48e6888eb03cc6e6809500d6026c07f826508fa36140d2815d08e911f60da909484cb419c22b80751cc9016e41080ff01ce449c0f7806b07de021c82b805b17fa2ffc62782651a42)) (q (ReplayFast.packedGroup 6 0x2147fa8453008600f41f883cf0aa633ec8a68cfc87a7016c23d80b50dda36c423b83d31bf20f9c7cb8d5487cf043c01f818d21bd0f4e03881ef012e01ac7ba8d55021e00fc03e86c71f821e443558ff508a60e341e983e71d6936c60f7809700d60c6c12487371fee410c807901320d6424c03e80851fea114c02183f1079e154c715914d1c59340e0878db092270b646a746ed83de1bb46ce831b04921cdc807909300fa35e401e8d028ddb244c7d682d51d120b34186836f03de1bb46ce831b21fa092487c87370702403c6b9909308ea35e4681d04319791bb61b78fad05aa3a241c08df92212355423a8cf91f2e11de12f8277216638a205ac47b00b611dc05a86ed189d32462fe86a08ddb041414386ed0551317608283cc8ddb0dec6e840b583de02d406681050202041c6138c57031e06743768821988e31cc83a8c69186e0c5c08790548ddb067414381ef012e01ac08a9055062e1bb41b18369059a3d4479b86e50e0b116c62e46ed86f631ca05ac0b50e8631ca36dc82120d513b638282a2816b0a1c2768d49016a06fc35886db0dda06746f946ed8dee01bc0f7809700d6389c02a8df30dda1c5c0ea836f0546097c397824510a63fdc072845320d51bb680c8d048db71b6c358d0210a27007c78b40b59a9207bc0358bef016a1b6c37b86ed0386364c08a8e2703ca37cc3588ea50a263a9a358c097083e3a9c74d84630d611bb66a4806b03de2fbc05a86db0dee01bc6488d93003a00bc14381ef022a415418b8e271be6086412f82450e6e1ce47ed871d0dd932465f7828703de025c03580e508a61e4483587171fee0924122831704be32441518fc51ae5300e29485488db7063c6f940b581460a1c04b837b079a0a8c830825f048a1ce47fb907f0e3a41ac36d91331c1202d2276c1ef09da300c0438ccf033a1f5c8308cad021e415418b8cef18d306fc143837b05d20d8a601c1ef00d62fbc1f78cbd19de0454143809706f60a8c12f82450e6e3f6c7a882cd079a418482a8c03062e31a46814d05a14e0912648c09700d603942298ff31fb63d441668df301ca3ed41b14c038e723f1c08a8fd103012fbe0ce81a51ae513b6276815519de3c6400f902089db06d41438edb1b2607bc03581a509da33ba410c2a31fee1c1612f824489db01bc04b809b0d7e039412f8453203911de23d81ef012e01ac02d84ed020a04040838c4f18f2315c6138d070636063c38290550492300c0eb80051fee1b4c8358477016113b623d805b09da375c62788211b7a021c6628bef1ace341437b8c909a0b064c3eb8d2097df0b540438cc517de324687b8dc297df07bc13390009043439466288211ace3c945f6c3811ba1208616a81ab104211e4690482183de04340a286f51fee09141338ffc89db11ec0f7809700d6016c27688211a0e32446828bed17de31e462b831b1fc243743828249022e09a40eb87391fee3f1c83587ff211a060a682c6f71a0a43dc7144d058dee07bc16c90811a0a1f5c87b8d3a9a0b43dc6bc4c91814607bc0c7906118ae37e418d82490e6e3f6c38487d71ae520860f7809700d61cd44108c790636069c16c90dd2102092461b825f188e1cdc39c8ff72186404c3b5906b059a08b4365834d0bee324414482a290431bdc4108eba96870a24153482183de0b6487b84791a751cd605181ef03221cd463c91130636092439b87391fb61dac38486cb1e46311a39ac73508f2355239ac1ef0636092439b87391fb61dac38487351e4a0e043658d4e8e6b11e468a44ed88f607bc04b806b00b62d0c4108d070e6a31e46138c570636420404d87050492311c0eb87391fee01c47e3906b0306114c2768c8d03823d0c0728c8505121194648473588f607bc39a8cf91fc242040878cbd0fae32b25a1c47b10422d0c6138c57031a340461b4b4383de0fbc6828cf89043208423d81ef012e01ac5a18c79184e0c6c0d3809b04921cdc7fb8fdb20d61c242298c47182f01c48774b4388f607bc04b806b00de439467c831b034e092439b8ff71fb641ac3848453197a06cc07283311051244e0d381a51b39208623d805b0512305c4108c7906360cc42e7891290430a240f7806b1042341c14481ef012e01ac35f825f048a0cc42e78ff7168641aa683c1a7033a37e25a1c45b1d7a0c6c23f8b429a0b418418d87d7049232f439b8c7f9fb61c2260bc05b01be078414f838119de1afc6394821812e33e4683831b034e116c80d447b80b63724719882118c611ec66f8c1718fe379c0ce8d0501d200f403380950dee384c6f7807f0d8e1b2436687910daa1c74710c0b11c1311dc0eb4def87e2104c20483fd1ca6392c7268063220931fe02d8c7f182d373e143904e9a0b063c6f38c7f820e352260bc82118c611ec66f80e9007a38cc6e48e49182e300c363807f18fe35042048e4f1c9531fe6019058982f372423d8cdf00b6063c63f8de68d970dbc1c08f87059a430c87d447b80b6040423d828720e638fa23dcd051c6637247248c171b9238cc6738de71c9234144108c6301e20c6c365836f033a1c140eb8c030d8e016c080809500fe11ec8418e1288f7019c0f582491fee11ec8354d8d9c923526143837f0551341602d81011b92339c6f3818d1a82340602c80b899cf016c63fce3f100f0e044034c6983860d8a60bc005000e3f82601c31b0e06) (ReplayFast.packedGroup 6 0x63c82a831706c60da418a82cd0cee323c26c870520523e8c11685530ab60fb46424475a23610ba0b9c19d03de01ac0bf8459191a05cc83e8c4682e707bc18d82490e721dac08a82d51fc2072c7c3413798ae067461b813702b620840b943e782aa016c1f38c5d08f10f9e08283cd21ee07bc23b90f7020a01bc400906107ce1d0c23a4479a1ee36f46908dc3010e33140c986f688ef0fbc830847682f305540f7805b020e05e423c8c4f08fa076c0f7806b012e066c0da81b3036e31e46238c8d0636045416a8fe905a105e60bc880718e505e60bc88071ba111f61bf8c7908f70c6c80186ca88ef33bc37b8e2682f3201c08383ef1a9205e223accf90dee38a21f3cfe108ee043c37b8cac82ab02d402d8dc902aa318c0338ce71bce03c40b381611c7e35046bf811920ea41e47248e5108b20f9a1d2c3a5074619021f3cde7033a05fc00a81eb060e384c8218cd6860f025c7dc415580b631740aa417f812e0c6c80d415580b602d487b8e1303d604146e48d41021e05546f3815b031a38fc6bf8fe10d6239220aac05b21ee384c6a08dc903d604148728cdf05b2363205ac0b502aa05fc07a8c6485b73ea4114417f82aa02d40bf80f91bd105fe0aa80b521ca03bc6714155816a03d405a805b02aa313c04380ef1989055605a805b02fe05520c0c0f901de333a0bfc0e71a9205fc07c8df282ff0a1c073907282ab02d402d815502fe060462e8c2701d6315a0c0c17f016a016c043818085a70b3483d417f82aa016c23d80b502fe11e4639417f81ce3174376817e830303e462b41799d1207bc489415588f6016c05a80e702aa236a0b9cc79060e30da0aac15520c2021c09b41558e6a05e40b98cef02aa31ca0b9c1ef02e605fa0bcc1ef0dda05fc8728cf902f232f20bfc1ef18f2311c0bcc31b0e1240ac124417399de1afc12f82450e6e3a2463f8d92826f30dc0c68c56816b11ec02d80b502e605e409b8e5a82770a1c083837f054504de1bd8287066e37346088c13052e04dc6a290751b0a069408a813b19c600f403e86f30d8e1b2416687030daa060405780b102fe179c18b86d906c606d46f4418186f6063c6e78de88277351483a8d85022a06941bd8287012a3044609806b0202411c02c8e1703d2010484986f30d8e1b2416d82d31f9e1aac3908147091e02dc12f821104260b1c2908fea826f0dec1438dcd007e01f43638703026e338c0c883e71b0a1bcc1698180826f00fc03e86c91f4e1b1c3818dcd021e0dec14390471c2e04ec09b82c3030236141f3c47d18d237a418b8ef2830300fc03e86cd0e3a1b1c3818fcf021e0cdc0d286f3028e05fc0c082cd062e0c7c1b18761036a1edc6f48ed903ad04ee080837b031a04ec6f44179816a396c05a847b02e6016c6e68e61034e42f46c283e719c600f403e86c70d923f0436a8d3b015e02c412f85e702f2351423a82cd1836089c70b81e70fc111d608c90c302b237a406f80cd214211d20bcc07d0d923e9c3638703034e0a5c08786df026e05fc19c8c1b02f134ee0c78de919f7041c37643e79cc237340d390bd1b0a0f9c46d4c1b83d2424c3a2cfa9044d1b7e67d91091bd10f9e08086ed1bd206346a283cf80b23d32137c191031e351423c8de882f33bac36f826e82e702d402d8c651b9a31746a2808719c6064446d40b588f6016c05a817302f20f3c662803d00fa1b1c6e881ef2032091412f828706f63ec43a243cf82f23744080828706f6411c6e18287210a42ca0bcc3cf035206740cd828703de025c03583e71836333c703803d00fa1b1c7e090191ec23fd412482cd0aa60c5c0bc836d0d561a7c1c68e0b0ace0f546ff4c1b87ce34ec1e7819b050e0dfc60d4d3b879e06940ce819b050e0dec3a286c7212601f401e803f1a763f8c65e4d3b86f60a1c8238d7908fa377a681c41907d1306683f824504be0a921e7c3e71a060f3a2f8c4590f210f3e0f783cf048a17c412483370d120a5c6778df308ea09a460c8efe9a070f9c2f8828706fe06d460dc7450d8e306a2f8c1ef079e091412f8249062e0a1c1bd8c69054603343a283630d8e0b3403e9129007a32f21f3c5f11a061b1c0f79019048a097c69d8df31bde0f9c6a74def82023e5a6d8c071037e039269dcd030d8e07bc80c824504be0404143837b0545340e0808287212643cc1bd903d1c4d17c61bf828721e505ce02d81731bae17c40cd81a11b7a041c1e98dd08be302d40b9805b08f617c46eb8cc5007a07bc1e790bd00fa09241228d670d8e099c7e08dc31ec20ce46e88cfb1b7a3e740c98f2b1a4133ee1c088e88be304048218dc32166097c05d4173816a11ec02d81730202041c6838cfb19f217c46fc4cfda0c602c22f8ce89007a11d403e836f0d8e3f042f8830c99f7341c0f7831b079e092266bd06119ae32f40c78d7299af3cac66b818f1bbd244e4898cee8ddb06cc1e9447799ae0b6469d43d38702076a0b9c0b508f607bc02d86ed07a6069c683847719f200f403e86c70d923f0480c8fa71ec20924166817302f2430c09c8d5488ef069c68381ef08ee3dd46aa810f007e01f436386c920323e9c124817302710f4e02d847b016a1bb40f7809700d60f4c1e78249063633e401e807d0d8e1b243668fc10f221b547d3871d1ec20b346818d55218637e40c78e20879f025c03587371fee403c809906b00fa)))) (q (q (q (ReplayFast.packedGroup 6 0x39263cc10d022a3262639c1270eb131a60348fd898cb018c01c45318a62318e334864098af0344067869f0c151dc614e877120b9313e0f582610489311e232855707b130de07180d1046a00840454c27837204840ac4bed88d22fb260cc19f1fba052a609c1bb06520a341b1429b86520a6a155c337047a0cb2152c2ab019e0a92608cf690ee930361a782b706592ffe4ea8bfd8b3e273a5fbc51d0a7d2fd62f6869497df0a341b54bed87420fa20ccc7150331244e157875505891b662eb86d89197177c3f3475f8ebe3da47a348af84a20cca410c5290b95201e38988049003184c34947e38fee19c23b0c64b0ce11d0e3be879a8e7f14b429580388dbf1b7c4654739a0820dda39ac7d30fd11c8e2cf866c8e1309442e647058d1a188c33847038ffe0ac480483228def40dc33646ed84a20cb236fc485115d1b6e0fb82568db3026404b85c08d9740dc33846bf812a024c358c1cf032d17de77187b50fe219c22e0c51f0b81161e146832920491596035878d1fde3e8c7f980110451157e04d80ff01c9148600f821889f70e6420b8f3c89ef15ac3e887e289db017405c44dd86360d3225dc05f043d123e36a878688fb0e54201847b87b2436c040447983621b82206c069096a3cfc79c814c87a70dc41a342d3808603cc206808085a314bc2e5426f86e240a487f8346838b010c1fb83d90317436c03f4181824244520bcc1b90315055605784f703ad0546082813780ae3c2208bc1ab05aa051205ac0ef00921144059408780aa10a4045405b80b602d40438e33022e319409b8de902ce05b40b08d451cce36140788dcd033a0254035815119c600f408c90791cd2116473741519b9a067404a806b00b2040408c90791cd203c422c87910d8e1cfc04080411c2e09dc05b41379cb6041c09b86ed1b0904de08b8c65026e05942508e66826f045c6328d4502ba33ec6c241179b9a045c6f490f71c2e0414037809500d631744008d451e2e023c671816902b6012c00f80571cce361483c8e63083e11e42288fcc822f01bc08b80ef1002338a08bcdcd020a01bc04a806b21ca3c646718d49003a00ec02b826f1cc2398c0d3845101621b4c3c8845308b2116c7348e6b036e157a043c11701ea045c07c811700b6021c08b805b026e31cc1f78150826f039c1c09087026d05460778cee810f315c0438180826f039c1e9411782aa02d402d813702a2045c6de8dd102ce34840b08d6720ea375c0d0816d023241e46ec8bff17fa07bc035809708b2145481486e520fe1eec3dc8249048a0c6412f84bb1bb60a2481380cd054d045e0a8813702aa02d408b805a82e706fc0a9411783de01ac04b8117050e05e4066819b037e070c16881611b2605cc0e242d1850e025c8978df3038b40a41bd848e82f3045c0bc81c5204e0a1c0f7806b012e2fbc16981611b2605cc16842d3850e07bc0358097225e37cc168d02906f630620e2c17920fa045c14381ef00d6025c5f781c5205241fc122825f05a605841688d9285a707bc04b806b205241fc122825f050e37cc168c37b0549071614381c502c2364c23e837b0d3e0dac1b482e10665071622984dd0a1d045e0bc81ef00d6025c683811701be03340e2811903820b4475c8459205241fc68242d185a60b4223cc45908ae3b220e2c179022e341c0f78479038a0c6c12487390ed6414c1b78c0c85b316042c38640822f409c08b42d183de01ac18d817f0492114c39b873920261dac1168f87069a154c347912f03963c0c23d41179a0e07bc035809708f20c6c0bf811702e604540b082d505a23fa4703411783de11e418d82490e723f1c683806b02fe114c27482d906de13ec0b081cb17ee2fd423e8fe10306115c14481171b4e13b40808cbd21ba09a477c44ed80ea039404d84ed197913ee0f7831b04921ce43b584531ae60b54285834c88f337e40b08d9c85b307bc035831b02fe092422987390ed6442a0bcc06b03de11e42fb852121621484683856502fe0b640e0817902ce44ba16cc4530a4201c427d816705b2333c22d809b0202382c2afc28901c913ee229852100e205e422d8d6120f20a2401690cf217111e62fb852106de0dec6838565063605fc2af824901be070439c876b069213ec34784530e4611e22fbcd4f02ce37ca27dc10f02ce0b4427d8e068acb35540b38df88abf0dbc038831b02fe092422987390ed63e1c1668159005a007c85c810101ca0a7c05b45218a4235cc0b38d148a4305740b08d3082a3055402d815117da14846e78dd68a432fb423b810701be06dc6ec84590a4206cc6b3452183de01ac04b81ab0db512ee0d786910bf2159c2af856509fe14042468633097513b684290dc88f707bc035831b034e05fc12487370e72404c7e3876b045a060c1a684fb0bee3b420a8c05b016a055409b8151020e3524083847b1e25123e83f84ec88fb116c6d9447b83de0e0423d8e8887cf041c6804151820e201c1f381b302a20dfc0ed4151900e0f9c0d981071d12076c0f78151122511e66aa8d611abe069c233817e87cf0f9c6c94477820e076a0a8c1ef0636092439c876b034e0dbc1a382cd02a243e21f3c15d1a9d05e622c8d5e82e711646d7413782aa07bc05a805b02f20f9c6278c57026e313c639817318f20a1c0ce81ef00d6025c1bd9075188e04540b18c8b0e8603340688101184e) (ReplayFast.packedGroup 6 0xb404f802f02fa21d4132887904fe0b0442c85230a8a1904323848b1ded05f629b817c85b70e0c134c2970c410906323874e847f318471d83f71c7905f626c85ae814f029c42f805b0136027c13f820902f908867188e3f0b76391a0bec87b105219bc3f7874d1dd62162053c7130b2e05f4053867b044221ea053c17d014e08862ce8876814f05f406a871301ae21ec43b865f012221b4307887d0bde029c439417d90be1c4c06a80d302fa1984332836d10f6035c06a80a1013e167c42e887510fa09941a188790c1617b4748417d8b2e08842cf85a310ea05f443242218e26165c33d887a82fb149c82d41758cc219ea055c2db010102a632184cb0d95016e02d885e814f035c06984f50a1a3aba048c0d701aa028404f86350cc2197c40f405b84d21c4c050809f00b6222c46388b301220d9446c409184d2016c38988b3118e222c40e80a10136024400e809f005e027413288d7111e08841068dc119aa389c70a817b02fa02ac053823f086d02962d3854880b7016c05287131096035c069809d116a141c420405b814a1c4c05488b5107e028404e809f00b6137c06980c9013a22e44258d0b105d02a645a8883013e0274120884b02ee372a052c3410e26035c06a80d3013a141c052865f06da02a46e98e8d068637240bb8854815302a446184f5119102a627584f911a1029606b80d30a0e0d043898dd7019200c404e867d09b23cf40ee884310a6050c6b280a5109e13ac42640a58352028404d8091013e05dc0ba88851036230c27981cd1ad632dc6b98d71047e029405483951f6d214e41884eb1065210e04e8dd31086432441848438286365a420c1771ba520fe06a87b7805e08ca1a0c8970682210a391cc8b0a310d060bb889910fe226c34480d701a6027428388951dc613ac3db8c01100909a6389883f04d2210c44b81770136027466180ad112509a66eb8713107e0d0442788c30c86035404d809f005e02740bb82b50d12372c6618d6504d21a343b1832105aa08cc6e34365848210ec72d4341907e0d04321868906ca1a343aa872310a221041068eea8e472134321868906ca1ffc7b780a1013e09944298849109610ec76c43658142027c2ed85e510a609944284341907e190c344834111361ffc7b7889702ee3b8c44a43419bae1c4c41f86430d120d042f287c50fde1a343b182b506ca0c840bb8ee1098222d21b2cdd70e2620fc3218689068217943e287ef0ca20d940bb872286cb375c389883f0c861a241a085e50f8a1fbc32883650e4722d4260872286cb0d0c19b8dd70e2620fc1b286430d120d042f287ff1ede035c06980a1013e3b8c46085070d4a18d42e8481f8c1a174a1b2c6430d120d042f287ff1ede0d94462881f1dc622f21b2c6890bca1ffc3e782b501ae034c120851f063e0d942df833702ee17a46e488878a0e1a9a1a0c6510c861a24050809b0122027c04e85e10f8a1fbc77e867109820d0445e826511750d0615a8241063e372c6c18ce11cb60d0405284551abd22066968d1f031e329241fc87f0e26375c06a802f0466221415a86430d12027441f888102ee221c6b28dc70d1a0b5444f4d0b83ba07346dd48878142027c4434889858e1d543fc8670910f178c2ec888704ca222244ec09b013e09f2448c53f0ea31f343a8488d855e04cc1634845855e0b1a21ccd27031e327221bc43708723eda0ccc1990d1920a6328864d11391d3e3a78eea904f1fbc3a68eea904b21641068874903f370c42947538876138a389c713107a208c09988588e2700b400e813d1bae027c04e87131086211440f8841056a0b1c3a5875710960ad468e4713805a007409e80d5005e08cc6eb87130ea62094414475390be1c4c016801d027a375c04d809f013a342c0a1886c8e272244413888d05620b1c3a987131a1e073444c4d0f832a05dc44b4d0b9a1e342c1be8d129a3b19740a18d0f05b9342e6858c97031e3432687cd0f0636342a3d8c65d0f61209615a809d104a20c416381770e96342c68e900905aa0c826edc01d005e08626ecc09b013e09fa6ebc0d3005a05625fdc56f0c810d96344809f013a0c8c5fd83648fbf1f7c3f44dd18fd21f3429e4dcd8fa616fa6e4c8c90686225a458c27d01aa0324154447d88ba11f239ac7350b7d22b6050809f0baa177c2ee88b104ca22b26e1c177118936f634487c4863f1a2418f48d58bba175446a4da78eaa369a44fc7630641226e050809f0bb6179444d889e9b670ac4797489b84ca226a6d7c0d501920a9a6d3c7f90cdd33460c88cd09b3b0a2c0fe82349b273eac0a24d8d850a35e218fc5db04821ffc804831e840b080c10286409b0b3b6426084eb0f7f1ecc3df85189aff025c8144d7983ea08d2681c3991a05359e0838381054535862b383dc9abf04546344d558132117c3c84d4f835e3fca6a4c5110a0135166a28ecf0a2a38126a2c5110a2e381a6a0c10104e602da69dc1bb06521d62698c6530d29348608381b501c934560838d07836e0392682c4091d2d33ee23883ec99f30a0c1534cef850609c4673c1f704a90d8e0da828706fe0d8a5fbc5dd17ed203640687ec99c711342258ca899bf188436087f48317062c1eb4cd7995e059464b4ccf807a11340584cc589be10f265ec4110812368a647c58b0475323683180ae99171f0c4024c85809a04e263fc09f051a)) (q (ReplayFast.packedGroup 6 0x3f8e3268fe29ffb08347fcc2af058920fe1d3883e9bd337a4346491392261a327f6c2b7069e0cba69bc1cf207534966928d37031e32d27f4c6391eb13f8e2cd866e9fc30d6c33386a49fbb191c3654531856e14c27ecc4f50e453a6e74d86a49fa30ccc7e6c32d0376061a7e2cf310a7d30ae1578c2a9f8713045d74fb9899e24727dbc4f5175534b669685509dff193c77f4d1f8bba347a164c2af05913ed683486708b83175c2e04f5d8d12191c6d94f438cca16521d4c3a907361522409cf5d102535ce3418f429a3f167c78448bd8f8a1f9c3f78f691ae619ba329c6531179202e68f87ee8fb3202c3ec4fa789f22ed27cec4f91d1934166828c749f2f06c41c34f5f9ebe19ca30ec7770c3a0de2406c80d0ce13dfe3278ac08fa70f446ad46958fa6205434a4f73842e153a7aec7f120593d367b482c69a6317bc6984f4b836203927a1c7c50fde40b260cc06918313cfe34187c50fde0d0279dc59f13193cae14182a89e4b07f4145825c9e47197c3524f219a6614546b147038d121c0a789c6830c961b2a784d0370ce52b36341868515993bfe26086ca912703d4449415581d60552183c1a7060d05fe0d3817e9c53118c71447e381ee1f8a44fc0f5113d353e0358d4e9a9311646a4440d835a103277ec0f51f853be60d881869be7011c6f94855835221526b0c4651ac139960778e649a430a1c6904ee988ba3d2a407c03d101d0d9e32183669cf707fc73d4e5188aa394276dc1bd030d37e60228df89da30a247834ecf8366054a44cc12111313b3608290f097ef16645fb4c8f8526323a764c33f0fb53af60e1912a9007041440147eb81d21faa725c1bd1c9538ce2b98e329d7706f4370476d8b8a1db2385c28b0e153ae62b386ac9d6b11cc14780e49d4f11bc27d4ea58c8e1a243f44e9b8c720cb274ac7f10cdd3a4e0fa82329d130adc180486586aa219273fc285047139f6019801f043d1e263c480030026062a73dc2e3046d39e60fa823688f711ec1164e758c7a164a738c5290a9539be0b090bc9cdb03cc3564e6b9f5601fa1edc38f07b539a613090909cb711b414785c70c111ab623d86ac9b7f070c8964cd183de08b25cfc5d50bbe17745cf4cc7998e33446df4be98cb2193c32a8be88b43168472d4b85970a2e1c2f58b88970b17bc2f68b849ae319a4293858e9437167450d480b9ae2202a733c1050551398e19982711eb91f666b887d9192935c61fe8d709cc3286472dc5a314ad323601e8c8c9cab07a4113421d83ee0872729c64b1dd21a4a728c391089610f2727c33306d939362bb88848e7707f439d4c8d81d2323403e4e4b82521d62724c1031169255e02784070a760eca303c95712d608344ac42fd814201c417e82f51f1219041d480388c0b181407186069c6f094413c4e338c6a18ec7c48e2d850a08d23c2c40508a2012422b838f1c5a1e1444b4e2d880a114402480ef09861d0e1d88743091138ae04a8115034a3eda714c09500da12ac0d486bb112d389e08288b49c43023c7c880d11c2f008c79e4e15855e3bda709c56704511f8e0c987e29c1707a47cf4d7fa0ba41fc6bf4e09859a304a663c193031a331a703c6370c7e0c22702c1ad1bff12d40a347e384d602ba3d3c29906f112de32784b70f4e1f8a6fcc19301d602c268ec04501d634723fdc2d50ff537ce13580b29bdf17bc19f8d309bd31d541654de78dfa1dbc2804c6f98de31c42058e9298df10041fa8c6e9baf193c3384dcb8cde3dfc1634dc981e61e4463486c7000a01f26e1c1ef1f3d3706406902c9b07369c4224d738c520b1a6b8c41108263b326b5c78b1fde3cdc7f9800f028d359628f85d70a7d357e293854a9a5b16cc2d885270a9d347e3a682ca9a3b064c6704d0f8c961a4a685c395087931360d28d5e98571fbc610c74d0589307e60f8c2d183a063c6154c1f983e30840c88c4c983f064c0c68c1e99c3427c058447b8032001c23d4cd58cbe19ea65bc48f0161322e2ee87229803198c185867a90e33e64849486790e2121443341c5871e071246cc7510589235e1c783b091a335ec62f81611bc12326364877d0761231e63a8163188523160ad8c429187230c0b081671a21230e696815d1add053611686f902992306331867a917b17bc34948178eee205a06dc0db01960aa2151c271054522e61a88386916b10a4047489f8d9a1e2c1fe83d7001201fa44dc5c70b92163a1e9c1a107a51ab63568228913306e40a94897871e0fd41eb489583d208a2449c489229e1e7240dc0511035223e02b90568057008c0158031006e3b7c253488b8efe1e52442c47107d1220e29785d290ff0344067869f0c1d21ce1cd844490cb199c351485589be0612425c1af2151210e0d281150299210603481ad205120fe1d48640905304940ac481d8356053240dc0fd01151cbe23685c307521122386c073046a00bc072419789ca1c340cb47198cca1a82279c64d0cd910de0298f90878318bc16443b98a3e14f21b2c66706aa1a921a0c64b0cd9029629380a4849b14a412685cc82fb0ee41e08038817b0cfc1bb40a780ba02f2048c0a1013e1c6202dc85f00b61c4c06b80d501a6029c42e8877068205f432f809106da183c43e83430bde3a421a0c0a10136007404f85d504fe1cbc43c417d8e26029c33e867b10ba21dc32d885f056a016c34480a10136) (ReplayFast.packedGroup 6 0x46c28d9c6431ae546c607d84591f3546be0319174900320444004dcd8c8a3732750c5670ab23a82855c067215546b62bf8d0292af112c4ab51ab88c6225a8d4c457095e225a8d3c45d072a0f5a8d2c1a5028d44960d69124a3470e3c1fa83b0a15b171c85651a18172467e0118444a33b14a42e6519b82c235ea86fc33721bd12e607980808923043424884b8a333171c224519782ee3b8a812d025094d46561588320a023133c44441d581e20754808807ea0571c24128902aa3270ef4052503f8b1645626f9c1e9207e39523f1c0450fc513760d384dc81db03b46f94b418d062d025a5c6831695464608c8ece9c2b191c70a487180d621c27f3c68721d1322e3228c8a9fab01a47ea426f834209ba6b5c0691ad5227e2b38fe71c251ff6204804300fd062e0b0889f07fa3cdc3fe8017000a062a8c7c1331e8d463632784c90cd91c467c087111e8d42de351828f216e0cc409381868e731ce4337518b856222260998888a3130e0c8c3c2891a2945a61ac835701c930466089168a30b073c28c4d519aa231d40ae8d94a3070a0413f829f04b9460627787daa2ff015c7c85023819e408a8bed177054d229e5e18bdf09d62f4a419c6370c7204aa295c52b07761522415c8330996133c415483390661344453517b8b1219028b2c6691dbe4592687c5d91dfd2fa629682150a9523165f48d0e85df0bbc32048c3918631544628c2e96971a243428b4a96831a1c3448b408667027404f8332a2eb02848ba5179850609628bbc283051217328afc5290a96457c88ac0630a913ec606f8fb09ccb012473241f98c7a07e488a475983761d62290c0330a4145d61cd80389e7f190c79f5171a2e234cc61c81611a2d45ce0868146a2e3316462481671ae931660ad815d18b145be146825c848b16ec122516d874e11120b9c30502e60c028b5c2950c1d313625a8c4ca2d30cec1bb4ebf9c1a3afc1b88e80927f24fc6ab51678cd245968ad86409bfb0cec5674917922e37f28b1c30522c30494320515f8a521744836854aa2b70ae48ad515d819e0344307515b857600e28acc293046937260358dc898f72e7421d8bcc8e07191c3814ad386760cfc569493f9b3e057463d4931926224fc27c8932a2af250c275893c8f1301b43c4411f823a047c320515181a203840f1514f85620abc56a514d83de05fa8a4c64f171d4106337902d2081343e3268bc09027204c687514788de10c28a2cb89098a2f0a8a1c26b191944f606780cd06d53d8e27c8f62868317b466f83409ec712347b15109a2121ffa89cc7930f3542de1ae90b7065944de4a284c9176544d626084cf12693bfe3218efea1530ab479748d98d0a42a2406c8d90a7d18c631884e48fab192c40645f7898217da349c06322a116fe2f686930faa16fa899d04d091144c63bc86d2a25f44243a5512d89b22dda3d1c2c70f4612e282ac2b720aa3a2287ac5ed21e944ae10689bc8f7f130c3df8ed8926313bc27a89308d2b1a5428f85be87731a141dc4dcd8fd2147c6e64c1198220b1a37fc74d0dfd44a67b884731e45449e2358506a24701d489a51218206023a3dac48d09d61ed4771511d874a446a88ac54900c608622fbc64f0bed221e071828f110d444e2398506a217049483d5063a0c63b62789c6431e2544267b784e497271a1c3428b92a20f13d43295105891a13ac7b250fd82fa152287dc2e706592fbe1998bef065d43e614c8620a1eb17ac5ee50f38532282a349c5ed0cae1a4a7b5c3511ed543c61578f2e8e6f07ac359873720b943be0fb90b8a1cb149c2a650df89d21a92834c68520d1437634386851795318e2938c62a10f1a1484346cb8e0a1d54162862d0c521b2a86cc59d1495240615e832c91ff240447f84c31549240626684bf1201434e8698ac509d62b02869c4f509de2ae2481d0d31206132455d50d3899e130448050cf8b462712784c6431e11432604e809f066143162398f1e922f133c26084cb122d37f66fe84c909a22db26fec91b098a24ca6fdc5110a2e37f215fcdfb0a2a3afa15ec2bd057e00e27b5c331065e027c31c8f6a9e5f191c7974fe99fd242c2861c35107091c163fc8704a1730a0c12b4f6b86a23dac19890b7851e1a8a859c0e30a0d1db6196876d0c8142c61a886a4a1531ffc7b784e6a14f0e6c22442c984120b22772cee51785429627a86550bda1a4a53ec5d514f929ae2f08a6a9fbb193c2628fdca1430ab4162501b869e0adc80d45938b2616442388f3c9ca713d42608e52a11b3cb410c50878d061a1c5e9508382e2420615b835b065d41d615b835b065941a63288fdc86f31f143b98378a0cf08342a047a38e9a1e8a3dac7b50f4a3d9253ec5df0bc229f2831c7a50f693d367a686230c5a2222610cef10fde18bc61048d98c522362405c80b0ce5418624684e29f6f13bc7db5059841a26d21e0cf690781415e33485330c81415639d832ca06b18ec31b90349e9b190c7a650478c861b2a820c64d0c9e2f0281ac22f0b291bde32186f6a05718f41965025825a21127a6cfdd0fce18a47a65021839e02f280fc2b70cc6190280dc1530611402615b83349e6308344d643b99e620ee2802c7550c520b12801c4b519612a4e7058c9e8f7b13d434946bd8f7a1fb232dc2af0cb61af23a8c64d15250b2e3a882ca9dc319a41824c2b98563b82800c65f0d41))) (q (q (ReplayFast.packedGroup 6 0x6dc23780750b1615dc64f8cb3004a236c0728103183a104c4148cad0b0207ca414c09908aa43322c0c5771966040c60e84130b16327c2a981b712be329c1f18c9723b60b54654822b1f520b4a1f1c3e3004a16042a9807510520b341158fc10d8e020401d8153024a459a4afc69f21d9236e30181b708de1432414c1591052048c16c48d9992e335c85e48d59b3a3282469cc2719311d7e0cd8156842307ac130821120ba1d7c8ca48cf8aea2fea460c4191c9922ee1f983fd190121be342886e8d7b145c2888de28adb3f8c35e856c91032c7c44048b395ca2d2419c8b12915b2c445b08339168d0cee19d8ae306862c7219dc33f06762b5a44fcae5067e0cec56c48839bea31540b28d6e90fb2b841a18b1a8adb14742b6487b82ca05ac0b68d0c90eb03c4806486f8d0e1a2459f486188a2112c656485f8636092242ec16102952166238903f0b1600dc88d4857833e12bc0a548538f361e4c21f485188e2446a427cd9d1b1a09fa426c4671f4121266348d6b106f005c1eb4835906e20d241ec33b067e2b5241bc83703a607344af48379416072c4b4483591e223a40e788da90630cfc6fe482f96762c0419c8b58905b270c7988a0c90570414047482580ae022a3a9c5d911b1029634486851145009601288588123331c44f4025804a029404888ad241a190c4128687105620c409987ff106e3dbc417882d10a61d4a418c849090a213a415c8ad1e992096426883101af04cc7a64091814a00942ce859f106a234c0488f4d02662142048c09111a90296012859f0b2e029441a84c91175029625e882b077a035c01880a5223610aa1bcc64306f11dc607d8770817b02f4764482389d20d92012c025116612144674025804a035c018911b01ae00c40128eb31e79207e33086788e9f00c488d467b8142027c44144398c7218f42c7437382ba3532158c2b118210096012887a863f34ac66581911b710b8621c8d1a83b733246db81911a4d009633d80250b2e076c46082e1066e0ccc42f885905622184411809b013e0c7c13f827d04120a5c162874d107a1dcc0e58372863f216415886890c8e215c18f8879241a21d441285e50e9d076e012867b013a027c804885f005a007442c813d1046218441e80d30192027c04e81cb0266076c68c8d29063634ba33dc025061a19ea389c0d701a6141a33dc0d301aa009404f809d0b2e33541b5867b0c720cd406980d70a1e03541b5886110ba21f442f886f10da0ce47ce40258b2e3004012871302ea016a012c02501a6035c06480d50b2e30043db809b005a007404f809d21920d4472786390c7a39d433d881f06fa183c09e887910fa21dc42c8823107a17d40998d249ceb18e473a521d993a14ec654521b813e02741ad9008982b027c04e8c14903f035c06a80a1013e207a90ccfef07b1485e154827aa42b00dc01a82c0a4271a142ec87c4a42314a401a82510e120994907c46d0889483604f80a104c93dce1e18f72a417094471b920984fe0b1e08080b885670acc09882c69ddf3bbc5fb4acb8b3e16745654149821a05226d3c6511b4e3fe282cd059149118be31782c4a40f177440650dba1b6469a81bd0371fc547c62f291f0a40b09446064fa59f4a14f26fcc6d51bf1480e7dd877aa40306ac8b951ff8bba47f628e8dd0a3f703d43fe51f983ee46ba1dcc5d7077147de3288738929f167c2ce894ea3470564019823aa2af01348d149319262455c4a651898cd20c226b2cbf51ffe3592747c52f0b9936667228d9905aa3a3a894c1b121953fa60db81b11fd1430e1a891291e46430c7b8476d86563aec3b650c3a312430a8fac52f0bf617327b3c2b11ecd47ce1b08152874f0e9c224516386020c140df916302a547c6106880ca3df19042ca8f8923dd440e0109102a3df0a441788232a3db17ec43251eb820607728c3c473230d47a62fd9000a11f11cc23582d09db719942fd85909b77423c849488b872210fc44583b28ea712343a94cc380c204f25b1c25106620cb40938eda963f2c7c6dd8cc2963f064c6614ae596c62c7c1a18ae49d73119475c51e7870242728f2c0e901013b760d080f90dd1348e302860908e61a9240bc28f04b91d6e76e83390eb502f640b80bc913f32bc691818f1a650fd66548c9f195611940f4838f07ea227a661cccd031a330a6ddc1911b75466e8468a570b322972846c59f0b3a294a635c05521191ede3db80e498bf010403f47478e3a1d1a463c8c702da05846ca4c41988205b40b08d8e9883317c6204c3f987e05b48cd4c5f82c631aa61fcc5f02c630fa8f1c0330279478608a8146a3bf047c09e4f2d9e5a12ea8eec20504a9476e235887283ab067c0b081d4a11f423c14e51d9872a11741ec51d7807a01fa573c6510c9e2b9a8e7c01f239d475615a8320a3a707040ab51d1944e02b44dc477183d609843b851cf806a0f1286ac19f21aa05123c1c15b19491b763c186dc9bf701542a4821e857f37ec15f51cd83fa0a2c11951cb9d2601540678f16a393198411c80df02ad471e0ab907b019a007c04551c588d20e8488d51c38aca0f648e0c013237f00647cf51bd9c6636342a746eb87f21baa8ddc4670bf146e6034806b05bd15b62cd856c98430a4c11c480d984218944064c21984219ba8dbc4eb0a3146d6235844485b70cdc3ee82da89fb13f437251b1835e) (ReplayFast.packedGroup 6 0xa9a100c19b183a02541008cab0aae119484c4201812a03842f48c1d245e00dc10081f503fa327488d858d1f423e242308d0d195948be60e845b022b045404a819b01be1b8a916c2cd046548ae03a802501ca0a1c1fa51a381ea42aa426c1b50386326c4268cb09a1b17341d3472183fa32840fa8c9d005e00a48d1858b0e42343465551a383fa32840fa8c9d006e00bc0148851195612d4658847307261a7c60d910d0211311e2c58850913706fc0ac447b8806156c23d403b820a0a1411a8f170cd2325c1088c9b234632cc011803b00aa015c90e8ca91966101c1088c9b01f201a4082808f2456107c6558457071e311c3c38fef0efa39d41d98ca110c2226c223522b996610ac2c58b1ca44f0ff459d504b846600cc83d4e49820e305a664c455072210fa5a4c00f02892c7e65a83f58c2a328a108c211163e32ca108d22b19560fd465a92271c9232bc22b8103026e32a46648c9f1692225c108878d192e3e8c82582cd21c6395464e522b88424482914c39112ad489e6528ed1194514362868cb0a44b0a1465192238526304290fc1ab00d20b540a68ff32016404c00a822c829b003c008814c908708b437c8842a347067c0d090a7992e0bde17b8ca68e4315e465980d1019a033c0648721183a3c1459f472183d608242c58cab0af232cc2a980e701a20104201808108fa1b1c3648cad2032468c3908ca304c2313c10985b5214e48728d1d1a308ae116c655858b1969468e0838c9b01ce025c8d15161824645828d1c0671f421e4464b819d0342326465382f7184d317e3098cb29837468c0738105183a041c64d8c1b193e033c62f8cab243e08d262fc1071936041460e8161033e025c03380e707fa3e6462f522184da32d290fc03701a2446a8d1c45508ae465665691c51955306e04b8161033e306c7d090bd059a116422d8ca5194e32c465a90e186f63af284ac1611a3541761308dbb21c24172806c4b51a35402684a8ca4a00705b40424fc9994a3f2464e4fa9820a328c2108b609f3b16d412e4f4d803a02840648025195a32cc045842109fe32aa798c5530c193c16037810501c93b362838cb09d9306843c84e75812e3fca2c0c0c1018a115c22a845908b632ac6568cb1196a02848e291870b02328a715c0c1018a041c22b845508b2116c6518cab195a32c465a8581238931961ce8c649c4f0bac64b4c4787b2311c2a9855b196a327c8ac8dfd80423c5a5b0c61f196513fe0c080f900da115404c8b61194613fc6e18ff29a5f1e443cc4b6196c232c40a88ce31952041407c84551c4e3c5c657801f0dd61e747f791a920f2325a5b0c15119c603e422a851509121e747f791a70956389c65744ff88aa0e547f783d90aa6469c07c806d013234bc65881a30a2a12d43c886e5192e1e643dc8b611132185c06780d1193232d430684df0d1e13fa697cd2f1b87067c0ce8db9992e35be44c8c989a5f01b404c845501f21e443cc8d2f01f2115465786eb19c63536213917e9a5f10a47a2808e95270dd42a9857f152506061f98ca900ae0fc47c840fb83d2115c03680fb01a211cc2368cb1195a02640c08c9b034614547cf87910ab61e646598b6107e604dc6544b6188ae122409b8ce28303026422b806d16362d843c68fef1f463fcc11381ad03520b3464b818119312d861ca8b6107b2156c6594d2b963601b465180fb008202043638fc11a56327c0f48ad5044e32d4166847308da32c46568d5511a706b40d488d3192d34ae58d8ca301f6010404086c71f76114c695855319aa32d4239846d196232b404c91a7096a325c8d1889905ee326465381a7215534ae8578cad08da3042694c103183a2c6c0208b3a9a4f07f40fa827e9a4b0dec6524d1b82b2325a38fc45b1969013e01781f5193a34940fe80210116108465982010836153490e8d27218e32a402780371a3632840f38d2904be084c38f90191a5606d40d88ca704863262695ccaf1936145c5244d2983ea07f40108c9d1a4a022c2108cb30402106c2a6921d1d9a349e6508c9d194609ec13089b69a4b08040fe8ca1041203440828ca304f609846928421083632cc2a6921d136d349601b8f3c9a37107c68ccf3d01a2022a686c393200508466648c9f020601b47248137195e32a41c78ca521c63c6464e803b03d2115c07d91a91c561e1c3c68c991fee1c847d18227059a0b54653821106fa304c6504cc987ea32d41498579046a008478c43f58bd20fd464b8cc919ab185c6514cc982a232a42328b491c9232bc44b878d1f4643dc64e8cc9050a331a664cc9f0ace07a41168ca505aa0e046e78ca687eb32d4081813703660f1c6088ca31c4e43dc78c8caf193a00741fa80e3198f413c62ac38119490fd686383f49823185c65a4bfb871e32a25b0d1a71c9232bc2578b6096932d245b0cf1d192d2d2608184b50a1232c258fcb1f167f187c6514b3b81ea020258fcca5163a0a240818f04963b184c65a4b1b87fa0fe41f98c1d195e031c6544b0185d63292572c2e719492b8e20d8824803301ac3748f9f0f2e006422042a381a20a341514ae1812e370a56ccca11826326256bc0191c252b5607d8a0b87fa3ae246dc5590ff702ac86643e38aa602ac0128077052e433422b845b08b232ac65a8cb100ea160464d81090726329c3fd8c9703820f8c0f940ab8006004405545818aa6)) (q (ReplayFast.packedGroup 6 0x215c42e48b587e617ca42bc457009e325c0dc8c99012a066c01d8c9f00d606cc64d80f90dca1ee47f98fef038232c407080df07e2217c65784ab1a921e261ee8d610d1e154c3068cb4809f115c01d8c9f00d6066c0278caf0f12326c07c8857096a32c40e181bd194e326463c82d5012a3fcc7ea8fef02c2307442e885f87e210a42128cb3228232a242ec0cd011d215e3c48c9b01f2115c01d8c9f00d6066c066818b183a217465381bb1932025442b8ff31fde0f741f8808e90af1e2464d845701f2062c60e804f195e00ec64f80cd10ad21763c48c9b08ae03e40c58c1d009e32bc01d8c9f019a487c42bc55b116a32ca3c4c4570076327c10881b1036e06d460e8c991962329c07a84b52175013e22b803b193e12bc0278c9b042206c40da8c1d1932329c07a90ba809f12bc1fc851702c6013c24cc6fd0f5e134a027c1630076327c42b804f09311cae27d8ca8882b00ec64f83ff1962105404286c7201e3f3c6a78ca7037e06ec64b8c99095a31e48d246f38e5a00ec64f806b03363f2c04a8c99037206ec379470b840a09721ffc03b193e066c0e081c3036e325c1ff8ca68de72364653449985aa329a1ffce6f193508068e28cac81e703dc07981159936084460e404f833606fc0dd81c3192e31e46ff8cb0807700ec06f885f194900ee08a8c97019a084464d803b0932013a01dc03b196507fe5728ca6807700ec58e404f91de00ec65a8c97009e0ffc655404f81c2037c027814b8afe08d208ac03b196a325c60e872b0402045201dcc9701be07fc11a8233029640fc2bc82cd195600ec60e8161193632940d881b7036a326463c8cb1194e1bcc892403b996600ec59f41ff819a008478b81ff0402325a0ffc1f503fa32840ff80cd193606c40da8c99066a329c652831b23ce1c2a390c41301ea1164855470b99423274651827b04c226aa379c6f50dfa3fdc3c786f303ce07d40fe8c9d1942090c12f82611ace328a379c235207e154c2bc8cab1966118c2018788822b326c0da8ca7036e32c40d88c9901be1bcc119814b059a32d47a884670df6045487f80f310b91bce64d81b5194e06c464c81ff03fa328419a831b11cd080660e80f102c21c2c65a814b03ea07f464e8ca1008201f436386cf1f9e1d243908ca7040239a43794721833606ec3908c79028d1c2e60e816101e2066c22d870b1b76000c0028fd49b77058438580f1033636ec03e800f1b2536ee3958067033603c47e54c1981c203345fdc41f12db385c04543f5996600ec1fa48ef819a037c6fe8232909b1bf43c783dc8933058c0478429195d0ffe1668211193603e424c43db854e328a0a5c0df046a15e4659903f195608cc1668553033603341ed83ff183a100c4268cb108c62c0464b84b50f123ce40a5484d8382070c0db8c970402326a1ffccb31e2e223c02a90e5243a23ca1edd03f1956037c11a8579196632bc1ff8233059a154c066884d11de32c40e081b7192e326c10084af10ae3c5c37e80570f1e0f6c65448efa07e32ac25588ee909b32bc0df81c3192e32c425688ee8de732cc3798ca2839332bc06680df0e5a30741088c9b1e2e058c0108c97194a072464f82eb04650726657872d183a084464d8163192e06e464c8095019a3c5c02a8c9d00ae066c0f4884d196648745fd8f9f039225ac872896c97f71cb460e80cd195e3c5c1088c9b02c6325c0dc8c99109a32cc01180e10aa6156c88d8caa92af12ac8d585010f721e2a426c16d183a04dc654808f084232ac07c8e288e571cac396ccaf19ae05b40d98c9a8e571cac06f8161192e3294396885f193d1cb6070845b0e5a32cc0b08c97194a19dc4ab8cab01e2066c03381b9193202547f98fef109a136c1f8842317f60f624abc41d09b521362a9856720be32aa396cca508b6037c3968c9f109a325c42fc2eb20951cb62ac819b0e5a325c0d98c9b01e2104c46d472d8336058464d81b1036e06d464c8cb1194e025416a822b1fae1cb4079876b10bb422c651484d82c21cae64d872b19491e2625a83dc8e57037c7838cd48e170b3406680df046647340fa8ca1193a025c385884d1bfa3072385c2cd239a328404b80df046607d464e80210472033478b8c1d04023e8465984650afe32aa379c0cd0af22d0c6ce827e8933066c2328499096a32c40de8c9918f202547ea44999ad6306404b83a7802632841ef85531b3908063858201196a30740788ca70336038406f806709320b347c98c9d0082308411991cd00fa154c2c4858b03ce3284363900f1f1232ac73a901908fa118c6568cb1074e06f42da885f193112661008cb5183a03c40cd80e10932327402086f300fa326436386c9037a3f3c3be8cb110ba051425a84ad002e32ac657858b09f647146548957195912661008cb5183a03c49178cab08061e240428cb10d8e06f47e7849919311c2e1008cb5183a03c4653819b01c2037c651872b059a44047f2868f21fe1d241e99091062e097c385860d1942162c18d8cab19321e240de8cb08e573074653837101e23a4c64e80411b76097c1308ca103fa1cac04682571956154c2e3847d195908061fa8c1d01e2080464c81bd1962119c91882cd1f2632747d09233a39a025c6505231994e32c4078819b1fca43fc845510181e20dc4880834aa45f037c2c58d788f1303c40cd8403096a118c3c4509984e2) (q (ReplayFast.packedGroup 6 0x1ac0928123006619042978b01952632840f7831b160209242dd8cad15c200d42298448960302547fb906b08ca11846558f4f19592a4e197825c91df2c04477458d8b0a163432049ab88820c5c7ce496d806608d24abc035188d23be019823291cf2154656418187fa060460e440d881a325a46ac235116f160c8bd48a5802a402466b4897835e1d7c1748ca690bb06b40d48db890b3019c2888459022a1e443cc8f010af9214e22d8cad10c215f42dd839110a5215e01b911b238a21441f58cad196a11bc658845318be0fc420e8421083232bc60e8ca919c614440218892908716b48cd8cb290070ae481a90568f7312d42b388428f1306ac034811502c21e243dc86c7201e3eec7e78145001e005c3ac8cb510b232ac22b87f31cea154c46a47b9822a1ff4654839d00fe0fc41fe8413195632cc2bf83ea8f1306ac0348115000600240028041028a327437e8fdb1b1a1e3c2a987f31956162c65a875988b63fca395c06b1942025c36387910d6b329c2b7c1ab192e069c6b7442f802a054a1a2c515034632ac22b83450aae32cc2148caf0bde255a1a2c5151956115c3098cb3085232bc25588b706890bf66548cab071e115c03680a107e2045400a846b0ade32d435a8c9b05fa01bc0828f05218e43441438c9f1942329c2b381a1243239d217ec0a108d615bc65a86b5193632ac65483f1002a3074217872b0aa6159c64f8d8d050a431c7198c9d00ca367473f8235194200cc60d8d0d05fa325a395c38f08ae01b408a81c507b205843c78ca5192e474c44c82e91932329c04a8edc8d6b00540838c5503c515be2358cab19520fc400a82891e0a10bc2b78cc7193515be00a846b05123c1460e8457022a1ad42a981c502c2325c038907923a6007c01a81250ade459a35ac04308ae045472d826d1942329c04b81a121550bbe3c78ca9002a1ad465584572352225c30b8c97095632d4658872f02a6474c65282bb024a0bba35ac61f0c2e32cc65a86158aee47122bec115195a218422a84888a6311c400a82891e0a00740128803196514062a9855b196610a48184499852a0414839441581e20ffe0b6807e87470e8c0d781a3194e326c6928dce87470ff408a846500da025c3c886c7074610542b38c9f1b1a0ffa20ac09708ca04541fe86b4874704541fe85530d690d1608a806d0422054464d8ca903460fcc7f84247850a0a9c12f85e91c66115c1e3846b040232b485787870f1a3fdc3c987bb074615f420a8ca10b763ba477e85f9048e0c5c1a2817b194e326472591ee882b11ac65690af0f1e1b441fe811504e20ffe64e804101010e8e6ce82351942079c12242018aa6080464f834b850a213c1534201840230742a98457022a01b400a8567196a11cc14486091e0609b42da868f194e08b486880e5194202740f7817f193108b60388c9703560b546528ed101b6326c1b7816106961da43b58fdb16921b92100c0150422326c7a684ff195a11ac8638f05193e0a242b38cb48393328c65986151969013e6b583d680770f2401d8cb30046200c6518211193603dc1d08cad01320e6465483a3006a00544308455009e32bc28b8405091222943cc87911d92067c0ce8ca7192e32641ba81590a621d62027c211193603dc6e18a931eaa327201dc3c907420e646548861080e245200ac03b183a00541f8804f19560384066896c807700540278cab01c21044204872b195d005608a801508b232c401d83ff183900ee00a8455195a013c655803b195e045e20f81f2807700ec64f801508b232c40e18ca70382325c16a81b7193606f463c81150a2e058c11690d4802b04540cd8201082a326c08b8c1d002a329c0df81bb0386325c63c8cb10a2a07242808caf095a12640a34501822e30740278c19195507262808115009e32ac01d8c9f033603340b18caf083e43ac7058c9c802b04541008117183a140420a8c9b009e32ac01d8c9f00d6066c07080cd0dca1c7400a8c97038232c428a822d03b22fec0e4472d8046022a116c0cd01be0dbc1b882a9194507260e081c91961005601d8c9f00d60454280819b1fe6404c0278cab05aa08b400a8c191faa1bce0b18cae8a0304540278cab0076327c0708099012a32b464c83a1037206ec0de8c97194e32c490f84ad1e7a107c6574117882a326c08a803b193e140404a8003001e32640dc81bb192e329c0b08e6b022d140608a82010076327c0cd90cc882b0454100803b193e066c10881b1183a326404a90cc822b03d407c81148403154c0278cab082a30741088c9b0a02106c20f8ca9195e145c100804f1956471401d8c9f00d6066c4308d2f091114060278cab01c20fb220ac553009e32ac0cd80e1082a0fa45f68399195a32a404c87b8882b154c0278cab01c21404657872d0f1232a46818cb3082a000c379478980861bca280c04f1956066c20b8ca9008642ac100c0990401013e01d8c9f0336115c0278c97037207040d98c991962326c04a80f910ae30741fe85010f1212ac65786ad0ab632cc2118ca90f73010c85547898076327c0278c970366326c07c8857183a0ff422b86ad0ace32d40278c970076327c0df81c101c2037c2a9855b0c1a32cc79185b08a0300ec64f804f192e066c0dc8c99012a06cc64d80f9038232c40358857183a0ff422b86e50f723fcc7f7851501c2037c3c4850090af) (ReplayFast.packedGroup 6 0x42c01a8027005a00540728f0501ce041c60e8c9b02c2067c0a28fd51e6e025400186cd193201fc093812907e2104c79a8cb28a1b116c65a858b0469119e1428441806648b216bd01322aa334211bc2cd046d09261698cb2803300d42338cb50a1a306400c8467196a0a4c64f8249051e32847b082cd002a055a124c01908ce32d41498c9f00d6048464c8295194e0a3c650831b03de0a2465180f305ae038c04a80350e52404c7fb8ff3049211742da84408a1b00642338cb50526327c1478ca10512328c0798295194e038c0908c99024a048c2a982d90b8a32aa233c0190c2e328c14182851942327c23387290a1a154c7fa450d88ce1ca400c861719460a1464f8283194207bc2868e131955143600c80e3006a446a233c1211932006430b8ca3050e329c1418ca106360a1464f81ef01c600d47fb82490b6a16ec220c44919590ba604283f11e790b5e00c80e3019e048464c8125024600d4013802d035206740d38cb11936329c1c982111a420a4465a8c1d1946327c16b8ad519550b5e00a922b19663ccc88d4019805a0b5c00c8c9b05d232d47248cd480330ba465a845b00310c762338cac8033048464c819d003232ac18e8cad0882119e2a991c4888323bc64f802d004e005416b80e501ce0064655831d195a0ba465a8125024600d45708ca1089217243208613196615ec88d401985d232d40168027002a0b5c07280e70032329c4778c9f024232642b3846508810c761748cb5005a009c00a82d701ca039c00c8ca711de327c0908c9908c20c7465585670883110464d819d08cd1106073821116363ae460e431d863a0ba465a82d7024a048c01a911b0cca19042b88c5e863b0c7465582e9196a11840168027002a0b5c07280e70032329c4778c9f0242326408580352236154c220850c863b0ba465a88ef193e159c2b442e9863a0b5c30680150242048c0928019194e16e41748cad0aa60b642b48caa85d3170c2e382e90c8116e618e82d70c1515a60168027002a0b5c07280e70032329c4778c9f0242326422e8467033a326c1088b1b0d5a3072233c0951fae0b3488c444180d602540d48fd70dca0b347e3836d062e215218ec02d004e005416b80e501ce006465388ef193e01ac0908c99012a0494091810b006a00cc34d869f0c8232c40d4831d195a117c26f86e50dd23f1c3cb8855062e110412e8ca115c2154c30444418b6a14bc686431d8b861122174c69b05f6393a16bc8ef193e04541748ca10032329c0908c99063a32ac237846908e232c46568cb50352137c2dd82d714850c764778c9f022a0ba465081ef08a601ac0908c99012a042c5f88bf308ce32d4239846d196232b40d484df03020e543728ff30dd23e7c7e38fef0f2e15842b48855234e110418e84b10b723bda233c1ef08a6048464c801f1c26159c3988ae10f1e06a42338cb1072a11ac65642e98032329c2ed8ca505d21d7a2edc45311de327c03581211932025400f86e520523fcc3748fc71f463fbc3cb817f196a176c2348cab0ace2b5c233c45301a20f643f984668bb7048464c809508a623bc64f806b0dca3f1c374879702fe32d47f98fef01a20064653810b003e00cc65682d704ba0c5c42a8cb108de32ac2b38395215e0f64233cc1d07e2022a16bccad196a114c04a806b0dd21e5c7f9900f1fde16d441082d709be32c42378cab0ace0e541ec8483087d0b5e2298035003e11041ca8391195632a41e283f10836105c60e88a5010905fe229810b006611c4239846d195632c465684df10aa0e544d5401991de327c035812119320254091810b00660cdc0d38467022a2fec7e3801908a611c4239846d0dd232ac6588cad0f2e137c42a839506362c04220401988ce04540908c99034e0cdc4778c9f012a04940918033002a05fc2a982d9195617146508a9305ae16d42e38cb1195a118c26f80188b8b069c01a81ef06362b847fa845d0e5232b47fb84490b6a092216bca930b8a34bc320417f88ce04540908c9911de327c0928123006a2d2463c817f195a311c794417f806a119c63c81150242326404a81a711de327c0358123024a2d24814907f17f61dac7e38337021600cc5f88c1b1526183c650868f0d3207bc18d84dd048619040bf818505ae0b3c28d85db1fcd306e03580150b6a34bc32085c5183534be34c850e98f3119c08a8121193202540d388ef193e01ac01a8123024a2d24374879717f63f1c19b810b006632c463c8cad09be215418d8ca1152616d4686c441072a306263ccc990892311e03585b50b8e306e8a68ca096932d246588463183321446554b4990a232ac5a4845d19592fee2338115024232640d388ef193e01ac04a812502461b9422b8455195632b416c91c49693182430685c30d321902233c11508cd2c062da8a931941119e65a84670242326404a81a711de327c0358b490dd21e5c81487bb006a2fec6588b010ace15646558cb3238a0fac656841909be39446544b018d2246ec2da8b0097f72d2401a83d51956474c4778c9f0ace048464c8095034e0b347eb4b4988ca11848ca4467996a23bc64f806b024200542a98b490cca2c045fd845308ce14325fdc5b50aa632d464c81a7012a40a43dd85f90d2232c484780150a1d2c060908c99034e0cdc4778c9f00d6048c0198b009693154c65a81211932069c19b88ef193e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8e11b8cb50032325c0d28095007632ac034845308da11cc3748cad19621e3c1514249846e32d400c8c97034a025401d8cab00d2328c07982bd0dd21e3c124846d08e632b465882a3872a12d40c083d68493328c0798019192e069404a8069057a1ba43b780c1193e092416a8ca7059a09bc11b8cb502e200d400f8027005a00546df8cb105ae0a8c01d8cab0032325c25a81a5006a1a3c28184df05d3111465642d7807632ac00c8c97002a08dc65a8ca304de092416680c1193e0b546538dbf196212d4016802701ca03cc0d2809500d20af4374876f20d63efc085803505ae1a3c28184df233232b216bc01522ba0db42e3831711cd0af600c8c970182327c12482d5194e0b34651826f046e32d40b8803b195600d400f8027005a0054229846308ba03946588cad0d3e21fc2e382a386da0af47274249807632ac22b8ca302fe329c0798237196a006464b81a5012a00ec655810b201612d40e4c26d196105fe13780f3046e32d40608c9f0032325c0d28095007632ac0348015039241ac85d82491f7e1e4c25a8ca1196205fc283426f81e608dc65a80c1193e006464b803b195600d400a80e3052a0a3c6538ca105aa0924231845d196232b422485ff0a1d08de0608c9f0032325c0d2803b1956159c23282370546328c079826f05aa143465342a3846e038c01d8cab0182327c00c8c97002a0a0c1438ca1194e07bc16a87b91d9908de08a8cd50032325c0608c9f04de329416a8ca7007632ac23281a5012a01a4374878f20521eec11b8567006a00541bd836b0d1e17e42da8e67183a0aa40688449051742bc656426f807632ac2328019192e069404a80c1193e159c7eb4237807632ac23280c1193e159c00c8c97034a025416681151fad030601980c1046e03cc7168ca2846f03040e4803304de0a2c14882851942329c6518237049109be060896c839300ec22b8caa818300cc060829102572b9411940c1822a03046598573006a007c013802d006604ac65191651dd904ae00c8c970aa6329c0608cb30af232d42b9812b00d200ec6558465034a0254814810b201612d465887bb049232840e483171e4a16d484785f9002a142a0e4c019192e02540d28069205243fc13781c9068d092600c8c97012a0694034902921fe0c6c7c3826f03930dbc0ef8c9a825700ec6558cb508ca006464b81a5012a01a40858035006600541668467194603cc11991cd20d640a40718ca11f7e1eec18d85cd089232b42dd88550bf2142c65840c1994e00ec6558457003200ec0b8859701820a4c08a8553192e069404a8cab00d2042c00a90290dd21b9487f878f1e6e11048928cb108e60fec1ec8395195a142c26e834d19420c5c2e38f24818320cc21c858f0c7604aa01dc0c1183a0b5c2a98249059a006464b80350392327c16a8ca7194a00ec05f81ad033e069409f8cb119363264237837d182632840f782291f821b1c174403b8392327c01a8019192e092416a8ca705ae154c01d80c1183a0b3465285db19460dec08a8ae11942304c64c80951f3e43340f483f1193a0a8c79e45db8182307401d82d70aa600d40798c1108e23cf41f887fa8a1b0a1c1468ca3194203cc57041c985ae092416680330b1615fc77681c8818309241668019192e00cc06085db194d030606082d7004e00b400a83e508423ea465980e5052a0a1c58f40c1806a007c68c403b8032325c00f80c1183a182c653850d0075182e12482cd0032325c01985db85aa327c2bed225046500ee0608c1d08a6009c01680150076039414a871e80773ea401d856988b232c2286c5691f2103062298249059a006464b8027005a00cc00a80c102c2116c64d8cb5191e327c16a8ca7052a38ac07240c18a1a0304229803505d1143603b845304920b3400c8c97004e1b1c7e0845b08b2160465a8cb10a1a327c16a857d194e329487081088afb0b5c2a982490032325c013801505aa3fd46538c7f19410b5e01a82d722350bbe30b922085b30ca465042d784920b3400c8c97021600d401980e308a611bc2348471047632c46568cb5193e06b404c811505ae31a41f58c9707e215a460e8cd711b6107465942d7822a006464b806908a611bc65881ad08d232b404c87910d8e092401a8143095a0fac6578417083e32a43fe8c1c8493006464b810b006a0924229846f08d211c46588cad196a06b404c8115201612b465782d707d6107462f42d7849211bc6588019192e114c0d68115021611a46568099201612b46578471196a0f946528613221e32ca124c0351e7a00641f882d91e6e1b341778c1d0afa327c16b8ca30bb6335c20b841d049232a22edc0f3010917168d68cb28a1b116c4ab8cb485af00cc16b82850a1915f61778c1d05b23cdc36686fb1f460fc42e185c51946030416b42ef85b21bf43cf83f10422106c20f8c9b195232bc28b857d05de328c16b85310e3d17161f885b98b7202022e1c4b90b73001c11342d98032325c2dc80c5034a3264093812905ae328c01a911b05b230422dcc5b9194e006464b810b004e00b40a28569183a335c0b0841d193632cc6908b3e8b73006464b810b004e06ac0a28569183a335c0b0841d193632cc2c082d7167d15a6108841f0de6326a16bc019192e01a401a8569050a0a1c1418c9f194e32840d5809705ae04547f9457b8df233422b4c019192e) (ReplayFast.packedGroup 6 0x20ac0a88ca90422326c2108cab068a13fc65882fd19590ba623682891e09013e0cf84af009d060622b83f3227d03ee22b808f111e3e440678ca900420fcc1c782350aa60f62043ccab193e021c64e80fb1821021e036811508a6034400c80150c2e32d42368473195a32c404c8395030221748e190290f223fcc2ad8fa30d8e3fbc65983d7201a12ac1668caf0b72021c60e40fb852e11b465684731962060404c811508a6038c00a80fb183a010469590ab0346326a112ccb508da32b42398cb103020e5404c81e700da04542298019002a2fc45f9822503ea07f464e8ca104c20ba48148ff31afe187c83f8fef189e0f5c1ec85bd201a12cc25884b509ee325c18c82f685d3234c0d681af214d0a6e14d8471196a317c15ec85702950a6e14d80150e1900de00a846f006e0a1414d870c806f11bc651911b006e456460842a3802a431c14dce7f04df041c136cc9b194a0b3417582e705da0b8c64b8789194d08ee0798019002a403c80980850b86335c1668158846703cc0338553105202ac656879107c6116c115ccb30aee32d20ffcc97035623620bfc5290a9d053625a812b82a6325a094c2930af21c32093c3991181030600c842e8077315464d402d9a763262013c1a31aa9006601a803b19560064229845d05d1006600c812b1935006601d8cab024e327c58d802d004e04a465a814d1962461c6518211183a39b42a98019192e01a4060811504de1f940d5826d194d04ae0948cb504de04540608127193e00ec6558019192e01a4085801f033e062c6348ff3183a058c7f783d282530454060803b1956006464b801f0256328c0948c9b03163d5c60e4129825204ac65180c10032325c0938c9f022a00ec6558567057904ae01d8cab024e327c2b381150182006464b817f033e326c1088ad51839030608a803b1956006464b8127193e05346588027005a03040cf81ab1936329c10883a7183a32d40958ad5194634541bf91508257038c78f40c1824e327c01d8cab0466329c060828d052a328465a809703de159c7cf40c1818209bc0ff8cb48183049c64f812b059a08cc653803b19560534658822b024e327c0608c990032325c034803315c23e7c65081e906520a6c6098c9d19de097c1b78f9b194508ae2a98567244104ae1198ca7029a32c4095822b196a09bc239869f1e6208ea119c03b1956006464b84af195e049c64f806905aa08ac65a826f1fe6403c809823b0ab60f446598e550b7208cc64e423b824e3f5c64f42339eaa3072115c12b024e327c01d8cab0ace3f5c0ffc03b1956049c64f85670bd205346588035004e00b400a809701321b7c6508cad08d6112407290ed0b923d0a095c127193e0534658803b195600d400a80e30256025c04c8ca1195a0a3c2248cb50a1e17242b38f430dbd04ae0938c9f0032325c0348ff3202604ac65a828f1ec23282095c03b1956159c1154129829a04a46584127829a32c4093812981c600542834127829a32c40608c990252049c00c8c970216009c0168033002a045409581ff196a22dc137847304760394166900b0356257c65341ff825600ec6558019192e042c01982a3183a0ff44b6855307ba1e2c79b8233059a20740ff412b829a32c401d8cab0032325c019812b02820fd465a82a3183a058464d8313195a08dc77e43f581823264094812700662352095c1150182326409481270032325c0858033025630741088c9b033e0a8c65a88b704de08ec1668fd48547030464c8129003200d400f8027005a00cc119823522ce15cc1fa412b8032325c08a810b00660a8c37181ab194e00cc09543a788e61a7c886431388d63c7a151c14d196200d404c91b5195908de2a98234829b00ec655810b0032325c11b91250dfa1e3c7ed814d193e06b425a8069022a402c73a83a6846f053464f82cd006615f20a6c019192e053416a8237194d053601d8cab054632d42b38019192e06b425a810b022a05348054237846e328c01d8cab054632d42b3843909d200541668ca506f60dac8008312887300ec6558019192e042c14182871942329c16a857b22490af690f8ca7194a0dec82742a3846e328c00c8c97035a00ec65584b50216005408a826f20160a8c16a8c9b194e0dfc23b426f806a09ba151c2371946045400c8c97035a00ec65584b5021631a480581610f060b5460e8499194d08de00c8c97035a00ec65584b500d2042c00f80f3046e30741088c9b057a32d41518c690dd2058c3c783d3995e217c7c842a38066025c04c8ca1195a0a8c16bc5c7102d0af60798019192e06b401d8cab096a159c0bf42a38182326401d8cab0032325c08583170652329c16a9125222e0f4a11bc0f30032325c0d6803b195612d401a817f0ace156c65a8cb3046e09be04b8099194232b4124c46d233108de00c8c97035a329401d8cab096a042c634900b02c2335c16682d51936329c1be830e82ff15948e083de818300ec6558019192e01a404a81a50182327c15e8ca3049203cc2a9817f196212d423186e90f1e46fc1ef417f846e32d40bf8ca70d3e00b415e8ca304de009c00a80f3054643b4072417f857a328c0608c9f0032325c16a817e857b08dc65a80c1193e006464b81a5012a00ec655810b004e00b400a8289022a0a8c0728f05020e307464d816108ae32946268fd519620b3416a90e1194d)) (q (ReplayFast.packedGroup 6 0x329c14a807301b6325c6d8809d193206a483c8cb081b706b40e440738062327c0f7809708ae013c60e83fd005203cc0338019002a1e447f987e50d8e404c0428227028604aa037c031193e07bc04b8457009e307401480f300ce006400a856f1fe6404c0a68226806300a49118029052e00c459f8cb2806300a4018803b8af23042018c031195600a414b801519aa08d4112870c806315fc15e4029809e307465180fb196600a40188c9f050a15fc14d4031822a328c014807500620054652806f21a200ec229846f08d232746588cad03d2026444a8fa301b63e7a037cca5022a328c0148075006203ec659804f183a019c00a8ca1012e3fd48098fa300e601bc072845308de40a465880db912e210464b406f9942028443b806f195901ce6508097022a013c60e806705120a1c65a86b50eb101be2b885770ba632d42dd887880770bdc651402980de32ac0188015005232b40398ca121a2036c0388c97009e307477e819f035600ea039ccab0062013c60e8029195a42bc3c68fa3040201cc64f8cd101ba3bf4166875f192d01ce100823d195600c40278c1d005232b485787870f2601bc07d8cb3002a01cc71982850f6e04a486385d3181a32d404e85bb1dd2326477e817b114508060148cad195608048228c9e840300c40278c1d215e1e1c7fb81ef1dfa427465a86b5048a0a1c84240299956115c0278c1d022a01bc0338019002a02848638c9f0052036c65082a9213a0a1c65a8ca70d6a39d48098f49029b0b3416a8d1a81b7005406d90d0805301bc00a80a1218e327c6558457022a00c40278c1d00ce053465a828901ca00a40388c9701ba32842e390ad04ba1a3c1a8822d194d037622b804f183a04540338ca506f6329c35a82d51cea404c668406f9956038c15484530062013c60e806f193e315464d80f1029a32d4239846d01ba32c46568fef0132353c6928ca6829b013c60e8115141503760278c1d08da0a2a037d0bf01f632cc4278579196a03ec0718cb3009e30741238cb1074632848e68cc704d900ee0378ca6806300c479580fb196600c484e8cb50422327c2b38cab0aa600ec5f68cad009e307465080dd1f1e32a206ec5bb08c2010c20488611116019629b85ae80770fc407d8cb30062427465a841d083232a401d801500ea43446508caf0aa6471400a88530a2e078c64d403b88de11a46588cad01320372018c211193e154c07d8cb3009e30740188b43054e32d407182870506159c6558d031952010c01d85b10b5e2fb47b88265009e30742048b84807703ec659804f183a0fc420e8caf022a116c3958415007500c62a980fb1966005414f8031029a32ac03a80651942025c06e8cb108de1d3c07240dd883232a420e8caf07e2013c60e885d10b1019607d8cb3083201d40278019002a09c4868806507c2215c06e414d80620fc407d8211193e045412f85531966013c60e8019002a159c22b8201196a32c410988430632328472d8271195a327402080810d8e3eec0a691a6863332c408a804f183a019c04b81ef1a4a329c79181af0c0a40a42da90e68427115c1f8811504be03ec659804f183a006400a8537042632742a38271195232841c780971a4a329c6a78fef029a0f5a018c0fb0422327c14f825f0aa632cc0278c1d0b6216bc29b80311956159c1fe8201196a084c64e82711a4a3c8c781860508da0992109c1e900822cec10987250d9d00c607d8cb30aa616bc2d8801517da00c4237831908e232d218cccb10bd220848008d25194e1a44151c5eb14c500c603a80e500620fa2108c553069503ee0278c1d0032005401280fb0aa6084464f82a31b1a045464e8041063232ac2ab8403196a020423684730d8e32b46588fbb234e329425a8e2720190c66142804f05363072108c0fb004a00542ac855b196a32ac144912281f703ec0278c1d00e6327c03a8cab022a115c10842f59f1208d207dc0fb1639084620186ac81f700940278c1d002a0a2407281150826114c238846d08e632ac6568cb1215e02643c68fef0f1e3e8c368821108fa010464e8d8d193e353c7fa80fb194e32842fe8cef06520c947314211804a013c60e846d195a11c465590af0f1e1b443c68fa31fde02642398cb108a6104c08a82890c0203ec64f85891676013c60e8019000a010c0208ca9193a3e4c0fa8c65059a0bd420640fb809e307400c80151a9e11ec0428ca7059a42541b5806f86fe326a027c04f0aa60f7418c806f1945013e0278cb307a60d14655804f19660f6c64f855b167e01be1a28cab01f632d40278cb3004a084464d806f002a0a2417480e5195a045422b83fb08e60e5465883d90a2a3fbc3ce848919c60f8e02b8f1687b703ec65a804f19660a4c8ac83dd1a4e187c1ed43dd809e32cc1e9c105167d0e9e02a906c868b03ec65a853119460c660278b6085ef0a0c84c40fb98be013e17b8cb5009e32ac2108e4d00463e42027c1150422326c0608c97033e01a422b804f195e10a418c878322fe32a41f988631fe63fbc07d81810a02327a18cc2111936030464b8115009e32bc21488eb022a030464b82111936013c657842907e645fc654404f88ae067c0b183f9095e013c009884885ef0bdc66a404f82c60fe402742fd884215fc61b83ec85ef084464d8f4d05fa0bdc65a42fd8422326c00a853105d232ac27f8cac85ef) (ReplayFast.packedGroup 6 0x328c00c801505e20be40168cab007632740618029189e16d430b8c57196900ee01480cf0196032400c81f5010e32a411b8180805b030464b81ad1962069464c804f183a00dc23c858c802b00a400280ab0d8e40640608c97034a32640078007193e00440188ca301ce033c0278c1d0032005469d8ca11f9207ac82e4005801e001c64f80110182325c01480e7009e30740338fcb000a01047ea8c9d059a0202008c019012e025406d4007801e030464b802901ce033c0278c1d003200540038c9d03d200ec36390191f82089c1668ca5002201bc651905d194201c41be8c9b1f4202540164071809e307400a8007193a07a401480e7019e003c01d86c71f82089c1668011203201bc651905d1942030464b8075182621c40d28c988023030464b8007193a07a401d86c71f82089c652800f0052039c0278c1d00ce05840398c9b0f220df4008403b800e32740278c1d0082030401480e701a201f466b80fb244e00ec65440078052032c0278c1d003201e407986c701f632a4003873120263e8c3c78071012e026465091f9195901c60278c1d0052030464b80fb1952335c07380671fe621040388cb11d4e32ac1fe8c05244d001e01480c1192e013c60e807902c2326c07986c701f632a40318007020e328c0078ca506fa335c11382cd061e2d82003c04f183a03ec65480290196032400c81e7000e00e49138399195503ce007804f183a030464b8079194a058464d837d0052039c03380191f8200443c88073034a3d8406dcc99018734ec6504011812e02540088ca1193238241134079801e030464b802901ce013c60e806717e22fcc0378ca301860dbc03c86c70d9a1b3c06d871d0e92326c14e819f10ea17843c88095033101e601480e7009e307403e80ab000601e206dc37d1949030e0378ca3001e030464b8029019e013c60e801500ea01e40d281ad193232c405586c71f82030c6558ad5196a3af434f82cd06d23d8416c40c38182325c0d68cb1001e187c30b822b05dd02ae01480c1192e067c64d81ad1962039c0278c1d0ffa02146548b1b082232ac7538cae80f301bc65180c1192e00a407380d1009e307403387911fe63f2c6e486c72026001c042822907e20f442a983ed195501d60608c970052039c0278c1d012e02540618ca1193238247d6406f801e030464b802901ce013c60e81071936067c7d68ca5059a0dec0188097012a2b62018c0c1192e00a40838c9b033e039c068804f183a019c3c88fcb0d8e010c042803119520ff4657803b89f632aa007c0c1192e00a4073804f183a329c0d5803b1946041c64d8161001e42f464f403b8052039c0278c1d00ce030464b8ca7035600ec7f990130f221b1c068806f1952003c64f82d5217a3f5c2e1855300f2489c2928caa801f003c0278c1d00ea010464e808183ea15f203ac00f0182325c65381ab009e3074033802901ce00ec3c886c700de32a40678019002a3f2c84a8c9b1d26020464e406f809e03ec60e403b801e030464b8ca70076327c16a885a807748cc007cca700de327c06d803b1952006404b8ca103fa02646568029019646bc64e800f00060b340608c970356039c068804f183a01d408480f319ae02043638fcf09f632ac8928313196102060278c1d0052039c06880811a5202aa079c1451f56424a01dc0db001e000c16680c1192e06ac01480e7009e307401d8ca3020e326c20481611b2601fa01dc0db012e328401d8fbb16c207f401480cf1b3a052c079403b809e307436382d3196600ec6ce40db8182325c0d5802901ce013c60e80670f221b1c06d80fb195103ce65585530301036e0608c970356013c60e80670052039c3c886c701a2032c064801900ea042465282e305da021c64e80411a5242ac055ccab08261712043c1f518c901d6014804f04de3072037c0c1192e329c0d5802901ce013c60e90bd059a030464b8ca7035600a407380d1009e307466b81611936041c651806f195213ec65583fd01b6000c0088745097101be02180fb081242ac36380111f82089a018c411200500a6018806f195601d401480c1192e06ac0d281ad194e3264658809d07263042018c08700de32ac0148031193e013c60e80f3022a32a40218409215602ac04c831c822b04a4650809f010e01bc6558075005200c464f804f183a03cc0338015073204547f98099195a11a4072828f196a04ac2a980ab027f0fc40f9412b80de32ac04c8cad08d200c464f8d030dbe1564659411580de32ac08a8f3d00de32ac0148471182104a6043806f195600a40188c9f009e30740798067012e2b847f98553201e03ec6548399022a22146084115809e30740148031193e403c07d8ca900de32ac1f88417047503ee0218409167503760cf8c9a810f116465880290062327c079804f183a030404381ff194e01bc655807508b6115465a8cad01420e4a043c56900de32ac7538ca9009e307402180c500de32ac0148031193e11542048b3b195a1b1c11991c480e70b3400c8015027e346a038c019002a0504095406f878e00a40188c9f009e3074079801515aa021c1fe8457196a1ab42a9806f1942027c14780e500e2325c039881901b7019c3c88ff321561f943639013000e02140a1822680e706ac06d8ca680df00c464f804f183a00a422b80f307fa1ab42a98ad5196a0f1c043801900de))) (q (q (ReplayFast.packedGroup 6 0x123a34ad16102a51a462ea8f0889c7112c27146718d0e0982318c143055e1e8a317cc531ada05946f8460f8c121a82171c59d0c9a17542f582e28c171a1c3f3460189820bba05fc0bf00fd17e60d181d68be31764784453d8a3a166429e417982f2048461381b920350cae320832b23b9091e1a890c9048d176e8b4822a8baf193432889e888630a3421845d3890e121459045c99c3619dc71145c78b56136433c45c58a5a07d42a545c3889a1faa170d0591399076e0ed82e08b7f184c30f8e848b7b05dc38145b9813a3d2a0edc1db03260634660457ba1a615ec56145a1936613144d745898b12167c73045898b42287217ec2fd01b50606228804907e60e3c0c0920307651616320858388d645b20a3c84d028d02ce22a844d0912413405945798c76129a26ec1a709ba0c6c3b38fbf03050bf602a8f17019e35e42dc81f505fa15e42c18dfa85fb162417e85848b13472c02a8f17019e35e40fa8589043d161602a8f17019e35e42dc81f50b0a37ea2ddc4950c8116e602a81f5077a087a2c6c68723fd162e34287c488db0064236870886e70dcc63645898b4e35c2247c3dd091e02d22c0c09f1d6915fe04a9014864f0c9c639457d81d23ae22bdcac909f22aea2b9c4ef09d62dca2b8c8270cd915be1a8832c8adb41e41844569a256275a2b3ceb11d4239122b2c91716fe130c48f453184a24672287c91712762dc42668bb88a1b084c2ca450b8d0e1a2454d43b98c8a0ee2281c1bd0311140632188bc89ff20c459444f7820643aa25dc5a71abd12e64bf8133121d12ce61881651a2512c60b18c288933177c2ee8ba0890317544e9447d8bba177c598447b82ee44bc7a341d981ee0a743a381d8856304cc15844798c9a15b223bc33923a9119e2cf880c8563072c15842bb8c7a0aec87e44618bba2892220c5dd124d10e646e898303a6262219dc33b115910c631c863f0e1510be091889a881b178487c40c38576030a201c6550f790fd633191c88683037c1a043e988ba342a1f0c44b19910f7622b88b485d3028417443db8a5e3b6a1e9c0e923ad0e9e01e91e4874b12ac8d5431d8cd60c721aec35d216d0e8e2eb869486d7191c36543698baa16fa1a5c6430e090d1632a8f6286830d5c443432182be316218ec64b11890c665b58b7709ea2dd2187c21b20ee087a181c0ff09d90be602f8f7a85eb06948f042f188be112c28a8e5122723de2148c28f0b8e1b6a027c04f07f222ea027c04f080a104463e404f809e3b0a11cc29104710bbe8178dd685db10cc292843082eb16a40ba4207845e081a15ac2b50f610b9e0bb910885c7337c33742dd8e021ea216cc5d5068107ee0fd854509750b4e7f18dbd0fdd0b2e2fd82d0857b199c18091f306090aa62e885cb051e183204bc097203905ee0a1817a84a7094c103429b85962fda145c303060a0a4417a41619bca35f40b08c6084df04cc878422b84561a92136c65104c3190c81c424786a208ac858423b80920ec436e80b0846f191c3f4868d0f9a1d54317853e846713046eb418b88ae062a116c579184108ae1c28383230e1a8a113c8110eba1ecc3188320844b03bc01e8cb7215d084e1d28f3c842303fc05d420184e20e9a0ffc6650d4907f619c8343169d07a622f8cc483931f9c315853c833309449088fd08297178c2ec8be68257201c7c0411b8236061a094c11b1df104560958115178a04545c784d9177612045b941158256045425084bd0a0a04a45ca8ba7173a1234275892f039a052c57d8f650f4a1f048db414b973a24bc0e68ab7026634d40ef830b1aa504a60a5812b022a04a40cc843b03d22f840e4895483d313645c08921039313ac0e687be833344b45ea417b826605bc37f8844829b0e941f5414b82562f7c5d28beb09b212045c4412b822a04ac5ef8bd312a607340a587c10fe23b920a5c4bd236e2f0a095c1150256052c8a484bd0ce231ec0a5892f039a2e5425e87ef0fee1c3c3e18f8309be06540998ab6829710ec523412b822a04ac2ec84bd0296253406b8ac88297421c08a814b0256190c49889431df624f20a5c12b0bb212f468780d7158104ae5ca8b9d171e24bc0e68d84825312045284115932e12144d240fb95a62b7a079c5d108da21ca06ec3291c95036e02a8f908197177c8d940c58bae3732061cfed181a0d3c0908d9d061103063158ef08157193c5d440878e764622040c035004604f203ec0a108d6341a008c01119d6336c1308ce480f32eb427a8bc880eb06c48f54073837a449a038cd5100e234440b58c4280e305940af8c2e80df45642e6404f91761024643403b918e220a01bc2af111100c631a905a805b17a48ce402985ba12b43ed401984a2174200ac63d0c6a0c02008c0111cae099c712401184d6098c70c400f81f217c2003c6050c1a11b42e840058052032c0028581009e001c0848028800f003c00280c50182325c01480e7009e3074083845b193632d422c800702c232c464f8ca521c242f4653400f800a03140608c970052039c0278c1d059a001c64f800f020e326c0b08fac801f001401480cb009e1604084400788ae32ac0278c1d08b2116c6588cb50b1600da002c007193e003c0608c97009e30740028161194a326c173913a800b030464b800501ba001405586c71f7640640608c97035a32c40d28c99001e001c64f80110062) (ReplayFast.packedGroup 6 0x2c3a2b6c89f116514ae2cd8934869719443a8407980f213bc7d342bd97ba133c4a842bb87ca141a149c6830d0a2c520fcc1710ea5053e0a7871482fb186413c414f8b46053c2cb85270a96082486781f902f9086607f827c83f3186c615417d81ae27720a7c66b0b11035e2cb80d70c3a199c0a78c03077a14aa0a7c61d01ae19ac012859704320ef40be8be9232615442a482bb042e18ec386814f066e0d543a3831505161d6415e414f8cce0a4c1a686a5029e42ca0bec0d70c3a08641de866b0b261c4c0be835506be35e40fc42bd894e12f441a834a83f3148418a82bd0c7a1b720bec5930a420ef4333859703f2152431d8c6b0d4a05f42b64593877a1d3a295c7150a4e00942cb852b0b25086606b80250b2e1c5429382188dc71d3c1de86e30e291e0e327864d157d1dbe42883d50d411dae8ce82650ecf17f422242859b3a0a123afc6670ada0d9234ac0df0d290e7e0e0830886970e7c1a542938cce0d34351829306111d662ce87488b8b0eec2e246c584121542201c6c508051d3e2cb85508e9317542ef8ba28c3b1c4c3a4861d099e43623a2c485144d187638980d70b2e1c541de8c030e8a1754843831d208d11d62ce89d082fb165c0fa817d08ea08d2145c6350c7a18ec145811902a6037c0df861c8e93167447a47478b3a283a23ac0e308e91d162ce8a5a82fb00d4011817c8e4b033c2764285846a0a1413c4723870a041c15347158b46286a389c0d72326035c29380250b2e086610c8be90a9214ac2e245938b2608bc2e285488dc7149c2cb854a8dbb165c2a445c58a4e0f0c27f421981ae165c6af85270a92018c33482191f1a17142c9406f9b3a01ba185c899061505f6012859702fa1c342a4461d8a5a08d400a461b9426130450b4619a02e09f22d9d18521be3dda043c2b7069e3fb46068899010d143e0bb875289ff1ba438f40d78b3e035a272c36508e6219225cc4730512039223fc5e105320de221cc5df0c150bbe27a86430871035e524896b02f619ac5ff847f181a035c2f082ef04a226da23fca0d039e28cc0e58a3e81af23cc26780d68873200430c87c487131a0c7c543779dfe28ca185c11901210c1608c830482f729244b589fd146605ec51f42ef8baa2952173c3111d55089e1a1918109de05dc11342d3863213bc27c8b6c85a313bc7e940bd89de02f215ac5dd236507f615a8add056a07f458b42b589fe0ce44188aee84df1b8c168425b840a096a134c899061108ae3228dd083a3405c07f83868397130417741958c860b4a0bdc1770bed04ae0e684c302f50316475812b032a1d144b080c503960744322856504d20cdc79184e9142e191411542698aca1ffc34687570eaa0ad44468aa4818b031409581950e8a25840e5865f216213a43228565142e08ae0e6868d19161d5444688fe83a3159425c8a948397159448e826f15550656062812b0cbe1d140e5864503a20654185835506ca1c4c11541958aca241c5748a8f039a04cc3468715032a05c41348acf21523d62134c1330aca36ca0e8c565108e25d44c4897b06163df41aa836510ca300439284bd09d217a42cb897f0e463a940e386c104d20e220e5c745018a04ac2b2898b123a2bac5bc8aab039a3df41b28647097a13a4391412b825603143a281d1143a167c2b286450d1a1d543ff8f6f04c2189c32486510c9e0ddc1738b23216213a40e5908309c9072e2cf81ca85cf1594173861a86ef15945538919026614021a6cd230d4507463a2812b0c8a15944c68f3b11ba1f143f7918d130d03160628a04839717742b28ae704c104ae3a28b830b12159436e8260818b04ac0e58a190c8a1d140e888eb06ee03142618a1283a32624242898483971d1c09581cb0b661a3c28781d0839716cc0ef8f3b087211fc1a6412b940a28644b089f30bba19144758a150aca072c09581331389186e483918f151d12e625c90f08b672e0c5bc8fb90c3511fe4c688dd099e26221a6c5b31c1d03160e585dd0c8a15943f387c520763da43b983370f4e3dc47918a750bd22d8c5be80c5047a41d4574888d155107462ee8645062e159468f87e7100a1f1445588a9123e2dfc7b487c30ee63e0c69b81d108fe06bc8148aad21fe22341a6461b8aca2e0c4c58b7916de18740e7864f1dfe186c7da4747897a1d1c50c8a0512c219142ee83778aca20141bb87c3066e3c8c2749185142d1d1e25e85890c3a28742ee86de8c3b15945c18b4d13162de433981cf0ff2187478443778aca1f143b9883506ed1d162ef85dd16cd1cfe61f873f1bc205946b4473f987e3142398cda3089636b2084c1090e051cae35290c50d4518c632e86308a1b18ec31f850c8e530d4485891130d45160643385808b73219c2dc45db90ce176a123c867048d0be643382f88577219c15d472590ce430a115c867045501f6433807c8e3f219c8b3470d90ce1cfa382c86712011c0e43391688e03219c8c346ff90ce45d237cc86722b505f6433817c8de7219c868455f90ce157a1c9c8670725039643380e48073219c01c46e990ce3b7a372c1cf0f4d0bbe27582ee8dc707cc2ca46df8aca3c22173c82305cd0a3612e8817051a1a8a36ec64f16dd1b3e31b916d0b063242365c5b10a9515963438a148a1f1594287402d847a00b235ac5fb0e31090e1948188808f011c13381eb015e412412146ad896a)) (q (ReplayFast.packedGroup 6 0x19ac1a6850d8b8a34b21a6c0a51e11096e01b80110dc6237404388e6840f0ae410342598cd21cec12c8ef504b6038c286401191ba00dc335801104f21b2c3924011802200dc1a6835507050d3633588dd14fa004401b86e311d61bda008c8dd006e1b8c33585b104d20d543338865069a033c14780bb002226bc24189b084d300dc33585b111ba29f437186df0a9a09a4473ca7d0e8d09a615b834f1fda2294134454d8c6a153426d917f1f1e1f62365c6cb11cd1bde5a5831d0ded23ae1a790550d9718d436547258b6234b45f4872491cf3034127834f056e0a1445348dd82fe0eec9068037078614a445488db89361c7a46cca4d090a28a2460c5d50bbe2cca3ddc5d50f7522362ea85df132915962f085df14cd00de01b84bd0aca0ef4469817f0dc6175c33787ef11822354446874d077a153c31d90248d231a444e940378aca0ef40bf86e30ce61fbc46088d5006e22364ef878d13d500de3718565077a05fc33987ef118223543a6888d20d225bc01b88f691ab12144e348d38b4e4392463c687118b1a1452148c1939a288c3c68a4c917b041414045658dc620ac2b28a110bbe3c241368ed691772ae40bb8978916b271c24189c4916717542ef8b6909962e6a446c5d50bbe2232458c5df15a1162e2c587ee911b274c4ca8af9111a24aa456c6430f8a3cfc3428ba48adb1bdc79f86870c5a26845628bcd2022250a079c25101e507661b881d883fb03ec0fe83d10ad922ae3118e94898b17842ef84c514e522a6738817f0cd62182453c269065d1c968c1872504b922966ce90fa8a9b16c42a6489fa1720dec196489b8baa29aa44bc5e10bbe29b206ac09f0136032406a9216912b199c06f8361069922262fd919c910f0fbc87b827c910b25c451580ad1375220e24288ec84df14bc137487f8b2e0f6c8464867936212144da45ff8bfe17f407248638cba218a35ac6650bf61ad435188671ff5163e2ef8b968577199438c86a30b1e070c15d487d8a5e19942fd887705963c042ca4879840a0a3243bc5fb239a3a3a230c5df08c121d633285fb05961ad4351846b06b2141a30ec64f0c391f7e32187de90e3169c402486788d60b2a28fc51f0a46294a431c633220921861de85b090bf1a1c3448a6e821304241c3485d8b2e300c30c44c9976e13244a4485b8bc2177c4d848598682339a2c2c6650a5e1ad42c282ca90af451c176485589f220c2429c76b07360992111cef504461a8a350d1b50d4121460c481bb037a1a923e0c7c11659110e22188238bfa172a3b3c8430ba217340118766903b207441140418082489a41ac44523b620d217fc2ff065d183e283860e909f189442048478b3a2c3a41ec847107a21f23b8c7710c4106fe6138bef037e0cba426c5e10bba23f2424c0790bd634c44534847968a2d7c19c8b0c905f033c068860c81f720bc07d834315a62c62418c683181d01e603c88309087482413c44418bbe1102420c6451f8920d62fe86a68b2717ac2c948338bc2177c2ee8a7a80f301e45e884eb178120c603c8bdc882711ac350437386e63642207c831081e104a40bc817189520c620984050822320a415c4870906288a414ccbd1891209e293828a8827104c20384091929208e48a84851235205e2048da486db06d41b642ff91320bfa3f4c7e9102d20762438483124920660f98cfb104108b68e6822d2339201e4038c608ab30a541c141659c8205946be43f798de0fda2abc5570ab2156c75145579c7a155c72348179d3a0ff463a480787fa38f2003c0070b9920160f9857710412006083917c88273b1c2098c808ffb03a40788ccc84cf384466e82671c610b567468d9705aa390a2b9c0cf01be077218cc27121dd0b4e16983190ae62e023fdc03f007a00123f4c41107f231c22dfc5bf1da6185c74147e5882231da3edc4b51d450fde1fb8e968f9b0a2430443f798ea0fdc74e47c1965613ac59747bf8c9a193c5ab47bd8c9e130437b47bb8bbe2be20e4c66f0fde1fc43e481c88f73027c04d88b08e6f2e6c2438b688db3206c63045c18412369a21dc43b0b8113162628a768b831b6439b85c088ef0ce423b818d23ed1ede2ea87c48f4f1edc3dc87a7127213044a447b98f4e133c2648bb70f6f1edc3dc86850c32242432785d504c11ee63d387b7099e132457e47b78c321a142ea826c8f4f1e5c4f5879711ee1e5c30c86510cda1fbc3a689d3111a25ba3d2c6430fcd1e8e4a3848512511e5e30c86918d0a1a4219aca9306691e3632392128183188c06046eb81f21baa0c5c0f1031514f62ee853c8f1316ac0184431864a10c2217c2f3085d00a632a80288edb191c81b475986521db239ac6850e6903ce07985cc839319140e4475380ce3f2a3a8c06b1be50d7606f835c81831a2c06040378ca200da112c44d044903de07b8ec8801f068c007465b8c8e196a375c4570dd5090634482408e0b4324382474f8f4e29923a4c6370a191d1e5a58f088e270d441a646dda26a44da30dc6650c351b160ab911903660e1230ec65113c1186e30185908c3318644e985d50d0a273477f89c88c3316740a780d70b2e187430d87490c31187630d9193029d186e2cf8b9f14aa2924342837683ff0d440ff4619877a186c30c89e88c371a1c3428bce8c33190c34682af0eaa1b14162459b8c9e194457f45938bda2f922c4c6510c9a) (q (ReplayFast.packedGroup 6 0x47c413689ad0d1209744f842858bc60a120c2c6510cde1fe43bb87ef0e9a1c3c15986bf1eee1adc19e8fc7030a1144358401b841647c43d3864d1fc61db43f787f50ff21a1c344870f0fa21ddc25d897d039e04c435f8f770ea211e42b5806d08ca1ae400d90ff0f1e212c30083d689771a243438a6904ba2cf20e4c643039218943118dd0893347c43388a7888871a0c3f3437781ae211a1a6c5dd06990d9e8f8885f0eda09843278a8286a71404311862d1b950d362ef8ab2840f14cc103431d8a6a110a184c7890b8d0bbe32a82ee860319142c642ff8c8a3e9212cc3550ebd092e3a08765068d021e0088087049619ac06b8619233621dc43f424b810e004412c82ff10ca1184125830904c21894326831d0bf60c0446c431d8e8a292a125c36510ca199c1aa9205181a0adc7f6824b1d76348c45b8222860321942f484e506ca0d5432187df0e6a0a5c11e838704f606dc2b9855e85ff0964043801108c20bfc18083098d0e1a244fc42ff88c20d4414582ff13d61a14180c61d04c10bfe23088c704d90ad60cd8506851709445b18e9a84b3004412c828b23e2219a145c833018223541704285937e194433889ca84b30044113ca4902971214512409f86ca21943338c0d0eb23fb2043c09f0b3e004404f822f002219ac043809f0c32052c06b8a4913fa25ac4f38227147d052e9058023233614bc12c409f850a027c0088a2d210e29440a582b4850b0a1404f85dd05160af6501868914a20ad63de8a3a851709740434285813e021c0088bd9093209745a386890f7a2efa04fc011013e0ad481687ef0f6646cc2c785df13222cc45c8919717150976128920b003e008c12c863d1f9a22ba04fc087056a027a12cc01908da111204fc64b0d060984008858f173e3edc6e0809f1025094e7bf826081ab132426084cf1271027e19b85e92055021e04380d5013e094c06b91f11379094e04f89d681830304427826081ab004452c809f8022021c06b809e810f004404380d5045f167c52c40d58b3e1a0c32188330d1a1d541bb80d4810f004432188331ae6021a06ac2e1158e3fe4584409f906646ca043c9bd14b247c44eb4037a42a20fa008c011010e027c06a85270a9e00dc7b983bb11b5027e04385270a9e00dc04385270976027c129822f04b2081c4378a7d0dc61714130864f10d908be04385270a9e00dc90d835b010e0adc33485c5045e0c2444c908084a712ec738920d02fe17ec2e288051005027e371825314fa097404f828484bb1b8c1298a7d210e3c22129c037010e149c371920d02fe171415c822f04a62d0412e84c5050b09848d982698c9e28ea12ec0870a4e00dc0bf920d0b8a0ae4117825316821b8c42d8f0884b73d142c04223856e229a059c0ef0165027e34186852289021e454809f04b6021c371822284b71a1c3428fc321b9088e130864f0c9a28d204fc6e30ce6021c454864304461fc42c5860b090a2f2a043c8a9013e021a08acb8d09822e62043c8a90dc619cc01b80870cce00442ef85d50229088e5c98f08822b1fe43bb87f70f862e6c5a985b31329021e37188a9010e0c7404f908704c1027e25e8011006e19ac45983bd0a9e18ec25383150515021e45486e30ce61fbc043809f115a0ef4008866b0dc619cc3f68ee7006e29f42a7863b0c7a18d42968315104e129c142811506020cdc3ea884906cd027e454831d0bbe421c823408791521b8c33987ef010e22b42ea8736810f22a437186730fde190c043921309062e22043c5df1e2500ce3438a88802b172c2c186a88023004425d8011077a00dc00a834f06a62374019837b010e153c2a891bd0c7618f431a870b013d021e46e8037002a0d3c1aa86e304b500ce46e8011077a00dc00a834f06aa1b8c12d808704f1005600888dd006e0ef4469855104ba0054111825d00220ef401984bd11a6237401b86e304d2096c2a782a10c7614b42538d012305096e12d87ef2081097601b8011077a234c46e82d900220ef401988d30dc609743f7866f205a193415e403380220ef446988dd006e00cc16cc36509ca225428340338dc600441de88d30ce61fbc01b825d006600542a8403391ba004437183bd11a619cc3f7825d052e00dc019854f054215448de863b0c7a18d429688a723063404253831d022a15b418e8481040a0b6446085df23162652019c6e30ce61fbc12e88dd006e428c47382b71fda227c019818684bb00441de88d3006e0d3417f825c869b00441de88dd04b609e42a7863b0c6a1c2c2b9838684b72d2c321825a85ff0ef44698269856e3fb44528899061218d42a74015802a153a12ec2b7181a367417f425b94fa1f12102c5d50bbe24aa04fc173003e210a043c54f0a5a45ba008c9170022237401b825d0a4e021c150854f09da09fc04f85270a9e19a47b983bb04b6460c24d8204810f0974293801111ba00dc335808722f2081c6d7850c84bb004446e80370cd609a4150829f1a5a16c427683c30a962fa413f863504ba027c061870c84d3004446e8037069a237453e80370dc609a43a382b7069e303439d82fe802b46f400a434d86aa088e33388650512348a008c0370022149c46e822304f20a042a7889d09da01741dd825b1e4a0d347a28364869b19a406890231e7a165212dc24f09fd088e01b80110a4e096c33488dd010e088c1038a7d0dc6) (ReplayFast.packedGroup 6 0x38fa299d0271a7d14be2518d3e8a5b3794630816102ce3ebc69f450f84121b8a128c251000d0e8e5fa88150d820e8c2ee87711ac90b4632b834305a1143675787db1b350d3e4978485129907a61c8844f03d244c40584333859a050c1a7867707820ccc23b90d72066321c70081671ab50f061f883c11f1e0fac01a907b10510d3e1f8834f07823e3c1f5803520f6205a1a7c33321ae40cc8e38e031aba059c64443339b5619dc6d442bd8042478a154c18f19e9030e1a78fed240a142c15b8333013e061c370801f006a0af406186350a1a4304154450d869e3fb4902850b030e0adc19986e1003e00d415e80c30c6a027c1c38f4105531114154450ba1463e5a0bfc68d200a0982079c52901e605fa280c133039a1c4227fc5df10610a1619b828487fb0ff426744f3820604da273c217042a00e2272c30d0cc60c52267c7fb00fd02160788084899301b404c845d1fe5074e17081d31059131613f82810506399a25dce3918da3a1c676857d1d2109b61368652896722bc31e80188963191c6f444998aee33ea23fc209002111e622a844b1ef1118e7e78fbb096a118c41b8e0488ef41ec0ab801f019a3c5a190d17110f611dc1908169187911de43d84b11859058e0b18d8b19721e146c4416382c6332c6f587851bd911c64d98299141109be2fd826e88cf038c85a415f927e12cc0b5815f188909ee8e68e7f04f511964f28143146110ee1f788bd011d0f061f683eb01a21cb2182c081027a1be418243ad9ea60e2a1bcce3d08c6390a129c64504a5093e470829911d1081e1e880ad19fd07be1278206812f07bc04b432386460e121b3c63b1ee61ba21a9c0810055086610c817c867f1a0c3de86111ca5001e294800683eb10d4830406f83ea01ba19ec647139d0ce62f78be682e719a40b94323a1960e0a098c5e502610b0e3418fd8841f083c47042bb89ca141c1b242b3878a129a142c2b70dd909b67ff853c832b199c0ca425d856e0d6c3764253877215048fe89d3041a2a2a098c6830261083e10688e2841706347714131841a191409841739dc204640b941f98bca419a0e4d20311ad06561ad8e88830b165420e859082631f9c1e08840823b11bc23886a6810f086c04341159dde13ca060d1f5239a0f6a055c11d058100a629b802880671a0c3438a468053167c014801b0412481a014c9c7003608242f1846717fa178c00d82090181006e0088029003626445cb808716a2073c5c581cb172100a6008801b0bbe00a406b80330c9e04c413040338022006c51940298036004401980ab022a00a4098c687090a2f1a014c0110036166c3d385df1fba098477f8b790b2e2c245e382af091a00a470a8bd90a3616745eb85fb05750456008801b090a2b1a055c011003600cc3d385df0c862ecc4cd8aff039e2eac3438d3706f20ce414b8b371c6e11fc5404033810e004400d85df16aa2d7477f868716b500a632186831e260cfc3ff8ee70eae00a200dc033003602ac08a8b930329045600d80d7006606148f880ab022a097409841858156045404380330036035c55089771562073c0c281c913a61a140fc41c984ba1d3a0c2c6430ee61dd445587c4815700445cf8115002202aa08ac0330036177408a81850d12065606b82610c9e287a0c2cb33165e1a1477f8b2a822b035c8d9820b041e0614344819503923c241a983ab097a04b425381150d9e0b2a107cb35173a1a2477f8b8e84172a5c558868903f33bfc557418585861a1c596413194ee193c24c40ab84ba20ca019c185003600cc1ad82b70bc604c4055832f02e207e477f85f7118907e60fc86870d0a2eba0fcc5e301ae190c13087ff0c4e3dbc51b84e7145d02ae2f180d706b60adc32190dd04c20cbc313864f015607e451b41318bc6006c06b813123e2061412e848514fe2a1c32786708263178c00d80d702621a1c14282608263121456140338036061406b820b0036035c2f191b3062e190c8f8880d06a6072410783ad0066097484382610ffe193c3e7899f117e2f0c5d88131087500ce8f891b300660aca105c5e32366094c3438ac4830b06142f1801b01ae190c43782610c4e193c51b89f712ca143c517418584da178c10581850036035c0e48353075604b41918689032a0984784864f097a129c31d86b50ece26745d6823d0b790c8e06b82c30d0e27e2161c353025a07241d582611e121db432784bd094e18fc2c28b3884db09b400d42bd8a5e1c7a136c5e301ae46cc15e420b8036035c10585e30c8609b434482610d1a18a432787630f0647d411e88bb064509b628580d704c2193c54c420b8bc6082c34491b304a5061600d80d7030a09b42f186b506cd09b606b85e323e209b434482b3a3e246cc542826084db46cc5384185830a178c321826d0d121a343bb8959134e1b944e642858c9e2722136c4851539082e8d98a9e830b021c00d89f10d12035c2f191b304c2193c3df86b516b1006e2cf801b13be19443d386430cde1fbc0c289c723e226c412e8dbd13e9061600d89df0ca2021c503866f0fde1d744b187a7002220cc4e38d8304ba11dc4fa401b8b3e0a142f182b3101a082c10791b303920d4c1d783ad0a720b0c19e801b0ca209b433786870d121fb43ab91b9030a28f200dc20f0f4e27bc43e801b13d10cf64ad826d0d0e259a159c087050a1e9c4ed80870bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x4047400f8006318400087d68007071c03b816702c234fc08c80131c86000c007907b02a622640b980e11b8e14948e28e3b1c7e137c178400f80ee071c0b68e4102ce34fc0b0811901e238f40078dc7094638ec11f838f027a016466e818f007b114411d400f80ee071c44c8160800701dc0e3816d1c82004c72181671a7e0584078863f0c7218f40078cdd007a02c416682f3056e0ae471c84a31c7602d40238e3d06f21a5427d8e43034603c40c78e39007a390c03380850192000c71840c98126095412f8727015d011e08c81531132034c6e3818f03d238fc1d091c503e60be40c28e1105ae011c71840b58946102471d40b180ee071c0b38d3f20660582042c0ff0126019c35d85f2801f01dc0e381671a7e0f3c0b0400386360254844831b012a060c26e8fc709f9000606480cd000618e405a8de50002337407e8c61001e059c2968d3f00b20c12007c00119ba03f46308067020238d47a28e43016a37940d1851508b2000c1fd80e7019a02c4718800f04be02140ec86c71c720c9c2bf8dc68163019c0d184591cea403c042400f8002337407e8c6100ce040471a8f451c8602d46f281a30a2a1164001863d0c7218fc07380cf0406095419583251b8e38e404a83711f6500067a28e43016a379428a845907f6039c049812709121e6c3cc86d5023602c4000800e823704a469f80b51bca033408d412788a2049c71d41299e8a390c05a8de50a2a11641fd80e7008a064c1c68e3b024e44cc058412781a211341eb40b59e8a390c00180d1019a033c2af810719ba38d40948d3f074e1c1c05a825f04c608747188dc70352080c12a8191021e454a05ac3a70dae033406780d10abe33740818c61016a170c09343d790e638fa1d3c1291a7e033406780d10abe33740818c6100060fec80783d302ba0e9c6be41299e8a390c0948dc70352033406780d10abe3374049810318c200f47a28e4308b20fec8d143a782463b3a1c6c45122663992124c1a1033e38e42178d7c831712bc0c5421d800618f431c863f019e097c131832b1c6101060ae852e804f476c71f40139bca1504630400d8c3e38d2001cf4501a2390c00185150a22379472081071c6a003471e8013083a12641f687491e65004e30f8e44801b390c242800d1c7e033406780d10a2a37942af8cdd020e38d4013825f04d6098c7088e310522004a013c0cd019e034428a8de50abe33740818c6107f61fac00486d6801b14546f281071c6a033406780d10abe33740818c6108b20fec1ca844d001a170c36b86d31fde1de48d384eb0879003622683fb019e097c13582631c2238c436d85b5087e1e54004d00f074d000e72180031c7a002466e800d1bca040c01383ff1c7d009e0818c61007a11641fd889301a21144013400d801a024c036845907f6039c06881a3001e3fcc835879900823fdc2448c61089a11440828e3f1c7638d402b861f1c8a109c2244127804e38fa020c077038e0fec066804081ff128c71d400d9c8e185c71a8105020e01b40064041a01e14ca013c8731c7500366f2809307f6033400786c70a7100260018e3d1c86040471a8009001a004e30b8e46801b38fc07e8c611c860fec009800d1c75004e22c80430896224a006ce3f072a03fc6f281a3020238d407e8c6100da11641fd80e701a2033c0068e311cea3bf47f785530c3e0f5c41786091c8a12ac1328e4108460312006c05d1c7e03fc6f280fd019e003400982750db608742a3915e802731840208e10801b01b407380270d8d002607f8de50346040471a806d08b2039c00486c7201e3eec73a800d0c2e38c41c682491c8d002607f8de50346040471a806d08b2039c30f86171c8a391c0098e311cea00247f7800c8027092472d8575107d002607f8de5020238d407e8c6100da0fec07380d1002600241c7906b082a38ec7fb8e4100ba108c224400d87f6040471a86171c8e116439780fd18c2034406683d70fe612d42a98d7d105e45b42228641006a199c0ac40039c86003466e80fd020203fc6308e350006185c30f84071c8e391471f812708f238ea001cc6100ce379422c83fb01ce1e64001857f02c213ee44c8dc68007019c3ce8799201e003c001807e880f185c30f8e470c2a3912006ce4308b20fec0738093001a35f403481ad0f221e64244844d0a690036721845907f6034406780c9001a37940818e4918c238d401e889308a238ec30b861f1c8e049c72243ff98c200f422c83fb089a224a006c0931c8611641fd80cf07fe1de400780670002003463081051c6a101c71f844d016610fc12f826b04c616d470886db1c61101e0338c6103e6471420f842108ee391433f80d711990ffe1fd80e701a21b1c3cc848908a2113471d8e3f09f607cc720841b18c200f41ff43fb81a20fc41fd8e41080a0fe471d8da11c790fee06883fb0ae6391420385768ae70fec1f8849907f6034472385730aef13ec71d457388123184082854d8c2e38d21fdc3f101ce201c71e810501fa040c036845707e60fec71a8cdd1bca38ec72280930a9a1b542b6d06b033a067c2b5cdc70aa322646be44498736092422483c51c6216d42a38c4f1c21153602b8551089a38fc1cd854d0a5d15460768f551c2115361e287e30a8e384208dc18f0236371a2a0c16102ce41f469f453998c23794299c3d302c2059c29945359e02) (ReplayFast.packedGroup 6 0x42c08680b08107011c0208d3f0106371c0c880168107009c03a8d7d0626390c0d680411a7e04340348093018e38ec026800301de039c22c8e3d03e60fc420f8f990105039e1f984571c0a12d437e878f0be5031e01380411a7e000c0288cdd02ca38f400b80ef032606446f28dc7018e318440384cf0d8e01d46be846301cd01d60908ece80a30004276402780ea33740138051024d009e0948e43086a009a094c46b233e01d466e8127800202e2074c77f0f3a1baa013cc6101ea009a03ac075015f028c6f24075886a02bc03a80e78626390a057cf01015d032e0008ae2815f390471e83f91c7a39040208d3f000603bc78e8d7d0626390c28884af021a115c0d68463028e049c3cc87ab091213542ce80ca8147010469f8193002d01d663080e9004f390471f80411a7e318401f8003082201fc36386cd1f761eb401388731c760e9409440278a2238fc00184691c7a12ac2694017800605a400b806300ea31840138e35191a097c0c1402780ea05a409f825f004e0fc4403839921823cf2013c075027e097c6308169002e018c0208d3f0272002c08580ef008a000c07383d3089a403c71f839b0dfe46d40fb8e431c6211640138de5027638e40d78e7480eb05a400b8063008234fc09c810d1afa043c6e381b9008a00043998e4501163c641f884251bca390428b86130c3e391c71a82e9051238fc03a82a6802f028c0008e11002e097c133826b19f238d200bc0ef008234fc02280af0dae3fbc09b8e4502d2058402b8139021e371c04e8017000600040458f1907e2109420d8de51c8238f428b815508ae0f640d081a30aae38e41c98e42826f05840b48001026d05860b08173027f31840208d3f027204346be810f1b8e05a4001880f07e2201c1cc83eb1e7a309c334817908cd04e60208d3f008a000c0b58e4102da04fc09c8c6107960f4a0c1c26320da38c20b9c25f014600040b08cf904cd04e60b4800115c605a40b58e4102da04fc0208d3f008a000c71e81390de21ebc8ed8e4309561444269413f87f204fc71e416d81de010469f8045000638fc2268ce082d703bc0208d3f008a000c0b58c6102da38fc84f8cce82db05ac630816901de010469f80450146000c0b28e3d07960ff20b5c88f02d3010469f8045000638ec73286d70dde04e40208d3f021a043c2b5403d9cca1b5c37780ef190a005c01e4165882e07ca0b0cc611c22000c8a18e34804f010469f81930a2a009a094cf011c79049e08684b51bce381208dc4b50aa1040620f808e81ff035c47c40eda3f6426c23c404380861052013c0e900060f4c01386cd1c861c742fc40e787a603a467e408398c2000c041402781f2000c1e986c90daa333c01340d388de06f428340b398c2000c88840418006034c720804101ce246c0598e3d01da0e640698e41008214441e48e4281db03fc63080d31c8201040598e3d1c76046400191fb0da21e7c23c810081cf000420284111c763184030808a8167034c72083f9008204b450984ab095e12a47218d7d232207047d78de50a2e2aa44c4850516ea065423d8b248083034c72080b3008238ec0768e3d024e039a076c003084231848fd86d10f3e046423c853481cf034c0208e3b01660fc4720800301ce38f42108c6123f61b343d6811909a5039e0208e3b07e2034c7208003078e0f74216878b0f5a134c28b85111bca390c0db91ea808302cc1f880d31c8200041db84270832318471e80e700060f4c368879f008212ac2578e431afa46446f286eb089a46d471f404180060f4c36687ad0082134c71f8511236a390a024c3dd009211440e440b39c8a00940698e410006000408d83bd01da106c059812907ca058428b85111bca390c0db81e3221a19942ed4161928a167c4a541299c8a390400182ed10ae00240708e43204e12b46be40b39e2a02ca076c0d31c82000c71e80ed024f12ac2578e4320fa35f208dce41000638ec2158f011c7e112c49281198a2e14446f28f5b1c8504060f98e3e81db248c242893281a7128c71d8003016a0fc40698e3d071e03b407f8c61008623248fd40ff80020f32076c4a31c76000407640d389b20fc42518e3b0006000420f841d18c2391402191fb0d921df406980ed88a2039e6808cdc81a7000c496859f076903268fd844b0722232205ac003103902ce00185051262390a020c40121b60f4a004c9370a5624ea001c00900060fbc63040038006379400081dd0012000c6f281b5036635f40ef815d07060f9c69f40138c26391a004c001001238ec1f18c61002602cc0208d7c8167000c6f2808580023c6a009c00107c6004c630407584be02ca009ce4102ca05ac69f811919850026000800907e210240478c608013004c00480031bca318486581b31afa05940ae84a11a7d00260098c611c6a337400484510dae1e543f580ed0c2e097c1318e111c8e38c40fb8291051e095c71f85b5199100260048c6080273374009805500a6384469f80851c8a14ec228804920e2000c6f286d71cca064403a8dc681633b3c6be40858002023c21484211c821e1471e400f88b6116472387011c85000e000800318c2003c6be815b079a34fa009c0011e2d003e44c800318c200040078d3f02d2004c72040778002004e289888f1c76371c69f818d20f2390c00983f1083e0de407c8515071a011e1f78cdc8027)) (q (ReplayFast.packedGroup 6 0x38fc04c8003083a105c7228e3b23f603b436387791ca23d6c72184f10e41000600780cb00023904007800d1c7e010469f80031c7601341c8840508960ec43bd87810ef21eb41f085b5004a108472286190232135a012ce3b001a38fc0008e41080a112c007811916c9000600780010201003e0058de5010a38f40058de5000235f400784b50a12390a007c025001e35f40068e3f1c7a010c8d380270dea1e4c1f480471c86137c6e3800b1bca06c41f88187003e0222023ce3d001a38fc1ca845d1afa003c02183df004e1bd43c9843f0b6a1bec87f85530016379400081b7008e16047188051009638e40338dc7030e140c00f80350e09019e1b78553034a0c6c1a4868f0c09012e239869f22d5011e71e800d1c7e0e5422e8d7d001e010c1ef80270dea1e4c21f852307d21bec87f91a707e200940208d3f021a01b404c80011812302c72382210ac616dc2fa90eb1c22012c35781ed008e43a46e34051801637940db800103c1011e036800d1c7e02640208d3f021a0e5402586af03ce002c6f281b708ba1e4c21f85b50002011c71c81ab03c20dbc1a483170311011e194916e804f003471f8e3d1afa003c02191a707e20e5422e8025008234fc086806d0132000c00091730292381417a920103360b347218dc71c7243ac708804b004e10fc3ca86b303d6090c7184027800202741c9800d0b6a009a021c0411a7e04340068e3f072a117400180010f0e1e2c3c98f37087e052470282f5240216d41668e431b8e38e404e8393004f088406e858706521a7443c40259afa38f40068e3f008234fc0018c61007e009c4038025234d009e630800f1afa38f425a8e43100e002c6f281b7008234fc01f800d1c7e38f41ca845d000603d403f86c71f761de48ec843f0bd6444c72340258f161e3c79b86d1017e45ca007c00d1c7e002c6f2844d089633741818e3a8017028c66e800f004a028c66e800b0a2a003471f800301da1b62012c00b0a2a03e40068e3f08be010469f83f1004a38ec026839108961d0a012c0a30027014466e400b801a38fc22a800b01463372005c00b001f014471d400b802638e40d0800f1c82003471f8099008234fc001802518c2009c0058047089e3472013c00d1c7e02640078e41002638e40d0802518c2010469f802700863374075844f1bf241aa021c3f11035009e0078e41002638e407c800d1c7e02640d0802518c20e440208d3f009a3fcc3bf83b1089e011a012c067081603c47cc80428027003c7208e43001a38fc0208d3f00060004051851719ba026c1c98e470026318401f80ed0822105471d86c70c2e017480c8e35016e3504821825f1c6238440f582448027028c66e800f1c82390c0068e3f008234fc0098e3d004a38ec22580e9004d00960008e430146337404d83931c8e184c72284270049009e2259156804b028c01340138002026c1c98e47038611bc07282870a99003e721800f002600940518807004f206c66e40258006010469f8e43004e318401f80f100fe1b1c0068e3f001e38f422e806d013200946be819f0f21009672180250146337402e809b0026284c0078e3d001a38fc22e83950006010469f802718c200fc078807f0d8e3eec1ec865900da12f404c80011812302c039819d049206846e38e390242309c1c982fb1c8e0e742ae803903ce1aac08881130c661242039c00d1c7e117403680990f21009e012801300022092012c00d1c7e003c71e845d072a004c71d802500da026407c856c804b010469f804d001a38fc3be844b076614dc06285048027004c1f8800d1c7e003c71e839508ba01b404c80411a7e000c00084250846318472280f9007e01fc01280b30d8e1c1c7dd8fcf07b2155c1c98e39034203dc73a8e310b0206f40e08dc71afa043c0c68ef303aa1d6c0a240139c76003471f800f1c7a0e5422e800301f2112c009842918c247ec0e286c7201e1de421f85eb1c8e11cc15a84c8802738ec1f88e3d1c8a004c6e381bd002f0094000861f0c2638d425c8e46802700940068e3f089603e40208d3f009a0e5422e806d01320004087818d002e337430f8613002638d47238e1105120e4c914853b1c721dec44583070d5616d471881e704e6095a009c0010c3e184c71a8e47051240f2007c00d1c7e02640208d3f00063a9c71d804d01f2115405a841f18c2034c6e3819d0ea500360078cdd001a02ba007c00d1bca010469f8003000203e400980e108d6390c00781a30a2a075c0c680b91b8e007c0c3401380024682007c0c71c76009c001871b201e47ec630800f022e38f2007c717001e000c0638e3b0e36403c8fd8c611fde390c0068de5004e01041ee811b08c601dc6be400f818e38ec1f883f303e638f2006c0c71c76000c000808318c2019c07a91fb0d8e01cc71e8469001a01f42dc8e431b8e11642bf400d80060284013808300e638f423491c503e6107472280751afa031c71d8c6123f6403c06f8c6101ea019c00080131c7206ac006800f0de639d4718400d801a3912009ce45052a004a03ac1b302ae05d407f40738006031c71d808318c247ec80780f500ce00040398d7d00ea06cc0ab8dc7012a024c0d481a71c8638e4235807d06be4432049c4571fe501ce22b80930006031c71d808318c247ec3638fcf201e03d40338e051c8601cc6e38095034a3fca049c0411a7e) (ReplayFast.packedGroup 6 0x3c347be80b9139200ce0a183d1098e0f046d490331ab5001e3408f7d0066001c2d589dd090e043a003c007006602fc01f8f7d13c217bc1d5864713ca13d41368af50bbe0312019c0070d02026c34080330b56019405c40bf9e2a294403cc4851459019678680071f1e1fa2003cf151efa01e44f780790c8e1a047be80bf0b5627740038064817f3df403c8647020a00fc2f786810b2e19f432480be820b1774081c5df15e9019601f85ef0d02165c33e86491efa159405f40079efa19f403c803f090e019458485ef0c8e1a042cb86490c6a3c3478a854f017e1eec003824d22ee1562003c251000e33bc1c5836d070502fe34183890f8a0b6a057c38304e20cb2032c3f100c901e634080790d0216ac019c0271e2a089c2ee803321e101e6788803f0cfa18d47868f1500f202bc0f2854e815f3c54786803f00f219f431a854f09ee0e2a03cc0b907ee33ec40c8d05015e101474c403f8d0219f431a8f0d1e2a3df403c803f0b5602fc0858123020604141c5410b96f62ed41fb837507d60fb467d8819006a3414070810b02b21f942568d9a824743ac2a740bf890e3df478a86811e1a009c05f8079007e16ac091867d0c6a18e45768a1302620cdc1a18129164d04c634b88110e9a0b242a74129865a0e0c1c2810705ee153a091cbdd090e2e1a01fc0bf004e3c343408f151efa00fc12f821b02522c4c5f28047055e179409141298b2e04c4529403f817e191c7868f151efa292c52f89e914a600fc2ee82d1148100fe340867d0c923c345258f1514be26e451a84f51efa27a42cb86350c720dbc4ff812914b6147c01f82ab06d104a6236870920ca1bb2093d20f0ba1048e6038f2e80f33c340138f1500f100fe52f8a5b007e294a03cc50500f212946a940bf9e1a2742013c0271e1a02fc4e68485156902fe0138f0d017e04cc3d140bf934612144c940279e1a009c096867d0c6e1a0405f84a71f1e284c3f4809b82a213cc1c540278d0216ac05f80270cfa04b42cb86371e2a129c1d581231476026c5d984851715048e5608abd0af609b205fc67d025a192431b8681094e0eac05f85ef024627345118a3d0c8e177c42a412389ea121c13680b90b56052a05fc67d0c6e04b425383ab1e2a14143408a51148e13ac75484bf017202fc2d58a5880cb3c34032868081371a0c0fc886910d6026a013cf0d1efa009c57b84851615009e33e8637025a3df425381250c8e009c324868102462bf45818af309f217bc27f412387563c542428af10246121c13689dd0b562bd2092cf7d139a121454840279e2a3df40138b0c824713d42758b0680db01b425d41218c8a0cf208dc4950926139c00840d581aa1a1401486190dba004410485d5016a240a08cc66721020d6c83a8fe1037a096c35140c98f6a026427080c8822f167c1bb411593620a64503411382c637c46c7815b1a95044687989b4821f120c579410d8d060bbc19f410ba1ea2f6a080c6611f0903fe33c84e50d0103e610591b681ef035c33740f59ed21fc47fc850f0cdd03c600484da81db1a143db40eb80760372074c3c30b5d039e24380b881cb123427c865310221f243d984e30a79037644188f081a70c2405c404987e60122065ce7904f501f6091807c81931a1c43140158c6e0052063c835088d03163418402817f166418040b9942e121450840b7856e066205ac64302fd02ce2f38912816339f40c3402d8cde1fbc3fa873d0d823b54016840c815f002c15140a38b820042050c5c11151026e29e87c90fba1f1c77385dd0bde34c43298def23621882026ce7f04720e0a022c7fb008a00146198c3b18521ab461a4045808a01346124099a0c64412004c00909b2252c242892c801323c426c84bd0136028404c80850036002404a852900de19cc3f7874d015e0c5405880a311c6369c47240b191c63bac6d382c5120a0ab43339162815f238c7758529015e369c1628905055a199c2dd8258815f028c1a8831105160c8c85183828147030c18a81948013028c00487ef0e9a253c4718eeb240e24446d382c5121a18b412e884d0f7900260048937022a24d2051c6731bae002204cc09911f5028604c834f0136024c05180a1097a00a4327866d0fde1ecc16584351db22502051c59f012a23ca050c485124502763438f08813712f404d87971271026e24282051dfe1a144954099897a192c24280990cda1fb4773809b12464294495409b81360ef425e864b013219b43f68ee7090a300c2d38923220e24a204dc029090a249a04cc4850b3e249c04ac3bd10b9024e1de85a7180502262d2881e810b082400d4083a39a3e5413c407fa1ae44641c3407d85ca41ea03bd1150a9501d66ea82a91bed01ce327857080db3a2c743840118d9019e2f387e680a3155c2b3404b937e26a410689e6808f15a452c4043841e23ca020c60705c2073c416403f8bda0e8a013c48515f5009606d843a802f06d48f54013a04e054c09284a6801f10647c7400d9c3e062c6bb400b8bde17b452d4003911a25dc12089808003009c71d800d1c7e000422680128003000c0008c61016a0fc40208d3f007e003c0138e3b01ea01fc368879f001a38fc22a84191c8a0094720800b1bca12242888e43036e005a013c0411a7e000c0008c61001a38fc05a803f07e20322012c0b5008234fc0008c61007e003c0058de5001a))) (q (q (ReplayFast.packedGroup 6 0xbf402741178036035c07b86250bba082429f87cb0c461e92087c0d7205a09a407b4107820e0042085c2170021041e10485e101eb035c05ac0b50c4618b480340ef8ba627ea072cc410c5d038e4e68f6713f5034e2f2820d11223fe2059c81b004d02be7f488b881431fbc3a68004812f177c77f407190e6300a035ca21090a28f201bc0370889019e1fc80b880a3143474c8cf7091e3a8a00ec3590542007438185ff0b9a173c31a8412809b16b42d88547085901162b888c106d500164e6914f01350006332866707060a5c32f805100ce00a400089cd1492279452582e30b3a02845264001815e199c332804d00a20e141c186670cca197c00080670052071c86b80b30cce435c12f84e90d4e197c332863500e216c4008827104ee438c2a380d3001210742508373008a11647a081af0f9a16d4035800519760574611406b80d603bc7ef809708a23962069c4e90d4e199431a8353015a3d043e640718a96152487184a5093e01c406e40b3a33616b46cc8b0503962bfa057c051070613a435382890e45019e5228a4f09d628e2028c65f0166275433389ed070a0e0c332804d00a226ec32481c700ce02bc52280d31ffa295c2468107110a02ec4b88cf3032e05dc78f869908d605c450088211ed5034e32f89d50cce27b424686870c6a1d2c32d852310022982059c6670c92199432f8385038e0e0c026805100ce18044f289cd070a0e0c3328667009a014432481c70cbe019c0148601149226d451e86870c8600445118209016502be32f866514ba292c0e58a4080cf28bc3438a390c8600a451989b31392278407a8067143d014633280d30052039402880e3177901463328a350c9218e402885970cde00443f78209015e1d344e48eeb13ed039606981c701ca180451e40e581a600a40e38665039603940718bd681cb071c06981cb139a1994324863901ca014452540e58b2e004410480af04e227ec77585710e9603547b781f504c9034e32f866514ba038c14f81070cce034c072810b04e23d042dc8c171e3e0b547468e5f1ba60c6c56d40518002199431a8549022e04740288699021d045e78f8525021f3ab42ad8e9e81c7197c332919b0b5a038c756811d1e3d042e32f86650c6a153c430854a81cb18e4894832e81c7197c332919b0b5a3ab434c805081a7432402d40cb8a4e199c07186030462186c7a185a70425032607982092142066205fc5f71db205c421a84b2805f351c6c3815d18cd007600e802f241a02fa062c68d04c21d5408b8ff9159502fe10f8dd8815b049c2e640a7903622f4045409b858a273204cc2c50d21005e1c18017071502362108e2080f70c8406e403380660f22032cd631b6a056c706403388de0f542d48f26800f02fc06e8007098627347be80bf01ba001c26380b91d6603941848121098600cc1578969147a292c5248133108a1a1c246851d1fd500ce05f80dd000e130c7be89e4800f001c096809901ba02fc7be803313ca12144ef403380660abc0958845147a1d2c24687570f4218c43d8834509d20cdc7918a508067050c4e589cd039a441416e816e800f026404d809901ba02fc032814301a6345c09989cb000e02e48908033032232fc181882880671ed44e64007817e001c06e809900ca050c68b81331396123401989c71efa034c1be8d9f17f219741848eb3139e27442f1851d00f60eac18180cb1b02166416782fe80f700ac7a084450e61019604c80dd017e3df44df81331a2e050403d8eb300ca34cc0e6846480cb001c7be89e9017e037404c89bf026601944f389e306de071c1be87111aae276404683471a861da48098e55053501ee7be8007017e037404c89bf026601944f3803313be345c0a089e304be0dbc05c83af1ab245fc1908c39038e0df41c0807b0e22057c6a5824b053900ce04c80dd017e3df401980a7015a26fc09980c500cb022418489e9017201943e940ad9efa02fc04c8033014e03740a180c91a2e04cc06980ad042232fa069cd17026635d40e689cc814f442c83d90d70616029c25340c981ba269c09589b48067026406e80bf1efa40cc15e80810fc200cc06481431af6042c7be8007017e037404c9033057a02043f080330192050c6bd80d31aea073417040d387023dd4069410b934e04ac82c40ad815a271a069ccbf04d6363a064cf7d017e037404c9033010200cc09689bf13ce012c0648eb3053627a2064cf7d017e037404c9033057a02043f08033009626a421b88d11eea336405689de806704b4044830901720fac84b803313be26a410389e88067050c01991d1197d02664b480bf01ba3df44ad8099025a25644b3848d09d618c204cc00712b2191c7be895b055e02fc06e8967021604d409789690286197441d8839220a032404c87a9072e1b0c16f81f10d723e8c11485530a3a15842aa896b0666034a085c96701ba256c0a18d1723a6358c082c4eb12d1026e7be907b21ae026c18540e58cb219744f440c58436345c69e8143009502fe4e48f7d13c2259406e8133108a191c3aa8a31090e284c1848a330bba1a343438a2e813741ec03f801f058d02360468e7b04720cb2032c3eb1f1e00aa01fc7d91f1e103a013c28100aa0c3a003c027000e0492013c00711c6001c4e48027007e001c78a89d7138e03944e54027800e1a0401385ab139d009e003803f004e) (ReplayFast.packedGroup 6 0x1d404b89c880eb273400d820900ea03dc3f7874d0fe2190c162862d1196288a03bc28514a901d601489cd149200d44f2407398ba0fbc140406f8c32204a034c60b00d5016e190824e809f013c21680b880ab08cc7b680be80a3378c6db84df1bbd00de10d82a50e7e039402382e103a611c426182c2800b014405c85a3000a134426588e30146242a002c0b900a2015400285a30f4e082433987ef0e9a22d4615836b1dd603244584005800a014405c84d10996238c01b890a800b01541048005116901560088050805b276c01689a880a300a402880b9090e2c22028c017116a00a405c801b041201442658b09029e369a028c01b04120004014805118562c42028c6830036082401486430ec21fbc09187c4809b0eec1e186f8808b133405c4039a32602e201ac035014500de2d180a2806b168c018c0950171005e014801700362a8c5a882090c863fe47b4843916b5005e00b8035045e00c201ac0310b2e0b343d380c1211900c60428029139d005e0148031002e4084524401780521ddc3418643002e2892018c02912d500be2f58338803b164c5f140178bbe1a3200ac4750696270c01689a680131f14345868501ea274a002cc2b0aca0daa001c82b01710006004808700aa004410a80030002013400a919300b600141468886800b0ef42948c0308520012004c003010e036c008400582360ef432080ab094d000e0438009002e0154150802f05ee007430c835720a2085c104837f06f60004026801510a2035433987ef0e9a0014242800300ea22042a291de805f00440434017810e004404380310a52005402a8017113a0004026802f006e099413a810880630154043821504122274004835906ae000430c803106ce183c06a85270ce619043f782ad0e9a0262018c055010e0024026821522de03440be402f8bfa0c743508822802f021c02a8009002a020c00b85970c320f6c04a8714802f01340048055010e085400b916f0431005e017804d038e082400a8017009a005443a85d70cda1fbc3a6800500ee121477587c0805f021c02a8215113a00040268015097a035429483670c820b0408f84a7077a245a00bc0af014219ca004c001002a19ac39583110709000604380550cd618dc31a86650022002415082f7002e15242d88001097a03542e6801d007210b425e8034800300540438055009a199402d8009054218d400882f7053e414433580170a9216c41f8802f0062000201cd1c5023a09943e6403598ba129a000c08700aa00443358311110e1b1472e8d95000231d46fa803b19e201a40cf870307a61ff4229900f1ce900c600a804d001200bc043866b0cca18d400b85490b6210a418886c501e21284461402f86c6027200bc087077a021c02a86650022151c00482a105ee005438a849f0196214c06a400980aa021c004827d0022074431a80090d36173430c80d50d22021c31a80090d36173430c80d5009a00441048649008900260438055009a18d4332801106823ef408385cb042a042c01a801500b600e43358031022e151c8e2827504be0c4403f813d06a6000400b80090d3a00bc30b8050806b021c31a80110cd6005402683411f7a041c2e58035088a0c4406883ac8063021c02a804d0c6a199400883411f7a041c2e5823d0412042c2a483a9088a031c0688337093e00c4045803f1426038c26085be809b005433583510206021c1a890b10e561ca47a28387037a0cc417b8010802b0464043804d002a0b62026c055010e47b4294801100de082407b87f70f861fbc3a6836509d20d5433380d70cd60aec3958f45014a0e1c8a582ad04e2214c13285491e02013425e80f101363e0c242807280ab027c043801110b23e343b5886f14fa015204fc0b1048e027c33583108163031404380b10cca22a47c688590ed5041e34d86670cd6040e1888000818b021c05886650c720d447ac88a90a42142c0c340b18cce03543248087118e411c23f8106815f3d7c28c409d87020002043c09d01ee1fbc043806b0d0e006c104874d0c861f141a68eeb08f9027600d8209013a1ad4014806b0d0e19ac3218589233603141a68da70205027606a8619173e02740354087810e0d4414580b10cca07fc39480af037a0cc418c801a81630d4414581250c723d642b7801b063202bc058412586ba1c4a042c0851b4d048e1a68c2b0205045e11685b10cca09ba039c981131e01cc4bb4107890230ac44d40cb8cd60b9a056c4ed050102963338361073e1a9203bc9c909d6272a02ac61901aa3c2200ac0a50a4e19a415b8641002a30540928366802b045c008820901ae032c8c98669014a149c0088015056e19042498ddb020e122c29b8553015a07dc836906f0b8a01dc02a8871092e013c09140cb94fa02d200ac2b7002a032c36d9074824b08540f7412394260b4c2828ec51a12060425b4107820e035490680a50a4e19a415b86412326046c2d04107820e045a052c1170022029407b87ef0e9a082477580d7112e02d2052c11701ee1fbc3a685270022082477580a50cd208541b390a10c81029606b920d014a228c45080d50be1045e8c988b4821f036c8bf854e802b17ec29382b706b6005463140f781ee19343278a35021e045c07b864f1465043e06b867301aa043c2fd8821111219ec25e80f70c9e1924008809303ee284c13781f30b8a)) (q (ReplayFast.packedGroup 6 0x3c1f78309000e008a004c001000a003c1f78309000e0024011c4c5004e080444340098002002424e8005001e10841f7800d000e077c152800b803e044a004c001000a003c21083ef001a001c0ef800b094e0a941e680d10a0e007c0b18e771ce633a46c780091d01007e0008007022a1214088400f801a013c000800d0cea0014080800f00fa004c070911c801f00040028309001e12740058833000e19d4096800d03be0404035868706a61dbc017801d91c6010c258400f8002003400381df000a0404015800f22360384016400f809e00360008675000e077c00283090202165c03586870756126c252800f1a9a002c3498833003a190428d800d1132447c018400d8002001c152832100b6010c62d8ddd001a172200ec001000e077c01140058002001c0ef80050112007433a801f093612948bf85430c82008e03e807a803f0d4c1f5804f086e15e4087401d8002001400381df0cfa18dc31a8663021e0074253903301d5007600080050cfa18d408786630c723c542828089000e077c00780eb02ae44640df83f501be0334070801d107a13b4306806c800b00047878001000a007c00381df00d60d4c01284a700463c0479e803301a2038404680bb0dc2004c1908016804b000424e801f025a001c0028833061a16bc21b804f1e660adc01c4023800200141a9801f000e077c03584a7009e0a941f7808f019a034437080130a0e111400b811308e200a4048810500c9005e000821b000e077c02181db004500160008005004a01f431e801f000e129424d81df0b2e01ac343917f061a0c8480f8016804b0004252849b000a19d41ce82b300ae007c00381df0b2e01ec0008057000e473c25281df00d61a1c44c911f02a641e41978fb1008a005e01b80168047006c46f40058002007c2cb867d0cc2003c00091030cfa18e400386630cc218d478a91cf075620cc0118057104a1bfc06780cd105e44f42e58187066a00f400240238002001c33e866320f6010200fc01f0002001c0ef8011092612740118f3d01c20094016c01300f5008e012804e803f126c881801f043e0004011849b003e00d400381df014e03aa011c49b0017000400880070f72002c184917f00920c342728543009a1902005c001000e0c34000801f00220374005807d00d60eac33186790c82165c28d82270d0e1184115400b8002001c0ef84a506423c5c7ab800a8023129c0088023005a00041848808805b000433e8661086e011a00ec0011e2a001c15f80fb03fa007474e402380020044253801f004600b4024867503f6477a016c001094e0c2421986751e59008e00083ef18ba10dc18480268023000425380230cf2198400880730865004621b80108047000401184a7003e00b431a86610a9e011c78580b2808f013c04083ea805b008c2538437009e00b4799814c805b008c2538437009e12640f9806b025a0ab431e854f0b961a1c5cf8f2f1169008e00084a7020200b468083ef01a2008a016c0010202007c42184a7000e0a041418e6708ce008e02780812235007e00080070046007c08083bf094e014c02f80590502119c88d804e803f00040118007003e129c029805f00b2011c140827f1e7a0a0c85a401f8002018c02e827f05020a0c02b84a500d6007c01180070092012c2a9905308ce413c0c38f3d0a0e1114016805100aa25ca028c0011e4647a438c8431119d006e028801b1a8a38bc26f8dc480ab25a42778055003a259202acd451d96324c1128d088097015c0748049800219e43308010808f0184027403580020f148e7907b0cc600d4172867c808b0004791805d005a0114014804712d101160008505000e2824024804501223afc277899e809327ec4e6899905622eea023c4eb1e4238340b38c92801312d4024400180121214000404183be03aa01fc82d05c2011c0258041017900f612983b90d0618ac01e8acc800b0cec0028eb700ce3b0201ec29301a62a32016c091005a307a01cc0ef1eba22d201bc8e3041e213411b4035873a0d4a018c32f0456005a017c121006d00b620880b88053131c05c401d897e02e200dc1c70d790066202803c802f25ac4e788f3149214044fe4015939a27ec1708240802300fc05c400b81fa009a000c001149d00260008a2a800b00bc00e40018c86005c00c80010f4e03dc53e80110fde082400440018032190c000800501ee1fc442d80688003002c000807900e9000600b80110412006432180950126216c00080f70fe201a2000c017003200042eb802d006a005200cc01700fe01d4321801901e60824035868700aa02dc4f080831226272200cc8d90c32190c06a867301da1fba005c017003601fc03a806b09de0064037800b090e00e200cc06b09de14a4298846d003217a4409859700e1006e03a801b0bc204344d9401b802e01d43258683236602a401840178052005c4f3808514b2006c1048643139e3fe42308f690885005e00b8029144a01fc07b80c30fde29543c689ce802f00a40428a590c9625ac03a8a2500fe283400b81cf13ce035c8d987391066176403b4085803608240148001139e005c23080f513cd01fe014817b00ea039c042807f00ea0254008867304121fbc3fb880b0e9a1ecc3e1806b1dd6257407c89f6810b01fc03a84cb098202e40088095041202d4041c5df143d01fe4e389c10d12) (q (ReplayFast.packedGroup 3 0x39f406690530159002e00080090cfa198c03580050612000400382a51e2a00fc10d801f1c350026000800703be0014184806b0cea003400783ef00460a94419800911321b9c88f801308ee0bac0158223019a03840e084452296005c00f80150036074c18f860680130004003800500460a94007842107de00340ef8309020201ac00480df019a038406c8f170056129c01084450c7e08d418680a51c0e14140dd800b002d0026000800500460034184806b0d0e00242208019094e04b400e40198002001c0118005049e0c24152800f07de00340ef849d0dc2000410d80431a72076c2e48e1d0032334a011c001000a) (ReplayFast.packedGroup 1 0x1400184d900010016000800701fe00040028309000e077c004867d0c6e198c00580111a9a037401d907b02ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32269 : (runProg 6 (evenMask 217) (s32269,get4 s32269 0) p32269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h40 h56 h64 h76 h84 h90 h106 h107 h110 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s32269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R Z5113 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6281,Z1827,Z1827⟩,⟨Z2868,Z7470,Z2868,Z2868⟩⟩,⟨⟨(R Z164 u20 20),(R Z4212 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5279 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u40 Z2041 40),Z6859,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7727,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z5480 u107 107),Z1389,Z1389⟩,⟨Z2426,Z7023,Z2426,Z2426⟩,Z3439⟩,⟨⟨Z621,(R (R Z4968 u78 78) u102 102),Z621,Z621⟩,⟨Z1649,(R Z5692 u112 112),Z1649,Z1649⟩,⟨Z2651,Z7223,Z2651,Z2651⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1854,Z6716,Z1854,Z1854⟩,⟨(R (R u56 Z2900 56) u64 64),Z7516,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4380 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z5341 u90 90) u102 102),Z1222,Z1222⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6889,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7752 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4848 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R Z5521 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2515 57),Z7062,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3489⟩,⟨⟨(R u7 Z713 7),(R (R Z5035 u78 78) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5742 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),Z7266,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4060 u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1032,Z1032⟩,⟨Z1897,Z6753,Z1897,Z1897⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7593 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4620 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u90 90),(R (R Z5389 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,Z6918,Z2248,Z2248⟩,⟨Z3335,Z7793,Z3335,Z3335⟩⟩,⟨⟨Z500,(R (R Z4877 u76 76) u109 109),Z500,Z500⟩,⟨Z1565,(R Z5565 u109 109),Z1565,Z1565⟩,⟨Z2586,Z7101,Z2586,Z2586⟩,Z3545⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5810 u107 107),Z1754,Z1754⟩,⟨Z2744,(R Z7310 u28 28),Z2744,Z2744⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4140 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5188 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7654,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R Z5436 u112 112),Z1368,Z1368⟩,⟨Z2313,(R Z6972 u28 28),Z2313,Z2313⟩,Z3384⟩,⟨⟨Z551,(R (R (R Z4909 u20 20) u78 78) u84 84),Z551,Z551⟩,⟨Z1598,Z5642,Z1598,Z1598⟩,⟨Z2629,Z7162,Z2629,Z2629⟩,Z3595⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1792,(R Z5852 u112 112),Z1792,Z1792⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7407,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z5118 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨(R u40 Z1831 40),(R Z6409 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2874 u120 120),Z7477,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z189 u76 76),Z4240,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R Z5291 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2052 40),Z6867,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4804 u76 76) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1393,(R Z5488 u112 112),Z1393,Z1393⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z7031,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3446⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4995 u78 78) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1657 u128 128),Z5704,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2657,Z7240,Z2657,Z2657⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3996 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5144 u20 20) u84 84) u102 102),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1864,Z6731,Z1864,Z1864⟩,⟨(R u57 Z2941 57),Z7533,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z264,Z4505,Z264,Z264⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5356 u90 90) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2191,Z6893,Z2191,Z2191⟩,⟨(R Z3263 u125 125),(R Z7763 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4854 u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5531,Z1487,Z1487⟩,⟨(R u121 Z2538 121),Z7070,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5058 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,Z7274,Z2700,Z2700⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4080 u78 78) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u23 23),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1923 u109 109),Z6760,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3018,Z7599,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4648 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R (R Z5402 u90 90) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2252,Z6932,Z2252,Z2252⟩,⟨Z3352,Z7820,Z3352,Z3352⟩⟩,⟨⟨Z517,(R (R Z4885 u76 76) u112 112),Z517,Z517⟩,⟨(R Z1577 u23 23),Z5580,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7122,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3550⟩,⟨⟨Z769,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z769,Z769⟩,⟨Z1766,(R (R Z5818 u109 109) u112 112),Z1766,Z1766⟩,⟨Z2764,Z7326,Z2764,Z2764⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R Z5215 u112 112),Z1086,Z1086⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z7675,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5447 u112 112),Z1373,Z1373⟩,⟨Z2401,Z6988,Z2401,Z2401⟩,Z3390⟩,⟨⟨Z559,(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z559,Z559⟩,⟨Z1603,(R Z5659 u102 102),Z1603,Z1603⟩,⟨Z2633,Z7188,Z2633,Z2633⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R (R Z5097 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5868,Z1814,Z1814⟩,⟨Z2825,Z7428,Z2825,Z2825⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1836 40),Z6469,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7491 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z194,Z4316,Z194,Z194⟩,⟨(R u71 Z1172 71),(R (R Z5316 u90 90) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z6873,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,(R Z7740 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z395 1),(R Z4820 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5498,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u40 Z2459 40),(R Z7043 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3454⟩,⟨⟨Z657,(R (R Z5006 u78 78) u102 102),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5726 u102 102) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7248 u28 28),Z2661,Z2661⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u76 76) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),Z961,Z961⟩,⟨(R Z1869 u104 104),Z6739,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,(R Z4540 u102 102),Z269,Z269⟩,⟨(R u57 Z1242 57),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z6898,Z2200,Z2200⟩,⟨Z3320,(R Z7768 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z446,(R (R (R Z4868 u76 76) u107 107) u109 109),Z446,Z446⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5536 u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z7076,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u42 42),(R (R Z5795 u107 107) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7281,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4100 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R (R (R Z5177 u20 20) u84 84) u112 112),Z1058,Z1058⟩,⟨(R u40 Z1937 40),Z6779,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3022 57),Z7620,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4672 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1353,(R Z5420 u102 102),Z1353,Z1353⟩,⟨Z2262,Z6942,Z2262,Z2262⟩,⟨Z3359,Z7841,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R Z4897 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1583,(R Z5602 u102 102),Z1583,Z1583⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7133 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3568⟩,⟨⟨Z775,(R (R (R Z5083 u20 20) u84 84) u90 90),Z775,Z775⟩,⟨Z1773,(R Z5831 u109 109),Z1773,Z1773⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7356 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5234,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z6841 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7706,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R (R Z5455 u102 102) u107 107),Z1378,Z1378⟩,⟨Z2405,(R Z6997 u28 28),Z2405,Z2405⟩,Z3420⟩,⟨⟨Z599,(R (R (R Z4919 u20 20) u78 78) u84 84),Z599,Z599⟩,⟨Z1614,(R Z5678 u107 107),Z1614,Z1614⟩,⟨Z2642,Z7195,Z2642,Z2642⟩,Z3614⟩,⟨⟨(R u1 Z827 1),(R (R Z5102 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6029,Z1818,Z1818⟩,⟨(R u56 Z2831 56),Z7440,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3903 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5132 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1847,(R Z6545 u28 28),Z1847,Z1847⟩,⟨(R u56 (R u40 Z2890 40) 56),Z7510,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4344 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5331 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2166 106),Z6885,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3254,(R Z7747 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4841 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R Z5512 u107 107),Z1458,Z1458⟩,⟨(R (R Z2477 u46 46) u64 64),Z7053,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3470⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5022 u78 78) u107 107) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5733 u102 102) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2667 56),(R Z7255 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4049 u20 20) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z6744,Z1876,Z1876⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4596 u107 107) u112 112),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u121 Z1276 121),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6906,Z2212,Z2212⟩,⟨Z3325,Z7784,Z3325,Z3325⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4872 u76 76) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1554,(R Z5554 u107 107),Z1554,Z1554⟩,⟨Z2570,Z7084,Z2570,Z2570⟩,Z3522⟩,⟨⟨(R u71 Z742 71),(R (R Z5068 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R (R Z5800 u107 107) u112 112),Z1741,Z1741⟩,⟨Z2729,Z7296,Z2729,Z2729⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5182 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6789,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3032 57),(R Z7644 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4716,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u106 Z2282 106),Z6955,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3376⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1589,(R Z5624 u107 107),Z1589,Z1589⟩,⟨Z2620,Z7148,Z2620,Z2620⟩,Z3579⟩,⟨⟨Z783,(R (R Z5088 u20 20) u84 84),Z783,Z783⟩,⟨Z1788,(R Z5842 u112 112),Z1788,Z1788⟩,⟨(R u62 Z2780 62),Z7385,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3823⟩⟩,⟨⟨⟨Z156,(R (R Z4176 u20 20) u84 84),Z156,Z156⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5260 u102 102) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6850,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7719,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1385,(R Z5460 u102 102),Z1385,Z1385⟩,⟨Z2413,Z7003,Z2413,Z2413⟩,Z3427⟩,⟨⟨Z611,(R (R (R Z4943 u78 78) u90 90) u107 107),Z611,Z611⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5687 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7209,Z2646,Z2646⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1823 40),Z6219,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2851 u23 23),Z7455,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5114 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z6325,Z1828,Z1828⟩,⟨Z2869,Z7472,Z2869,Z2869⟩⟩,⟨⟨(R Z165 u20 20),(R Z4220 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5280 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6861,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7728,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1390,(R (R Z5481 u109 109) u112 112),Z1390,Z1390⟩,⟨Z2427,Z7024,Z2427,Z2427⟩,Z3441⟩,⟨⟨Z623,(R Z4979 u78 78),Z623,Z623⟩,⟨(R (R Z1654 u94 94) u128 128),Z5696,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2652,(R Z7228 u28 28),Z2652,Z2652⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1858,(R Z6721 u28 28),Z1858,Z1858⟩,⟨(R u57 Z2938 57),Z7518,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨(R Z1229 u84 84),(R Z5346 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2177 106),Z6890,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7753 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5523 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),Z7064,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3491⟩,⟨⟨(R u7 Z714 7),(R (R Z5037 u78 78) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5743 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),Z7268,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z5168 u20 20) u84 84) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1909,(R Z6754 u28 28),Z1909,Z1909⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4624 u109 109) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1296,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1296,Z1296⟩,⟨Z2249,(R Z6922 u28 28),Z2249,Z2249⟩,⟨Z3339,Z7799,Z3339,Z3339⟩⟩,⟨⟨Z503,(R (R Z4882 u76 76) u109 109),Z503,Z503⟩,⟨Z1566,(R Z5568 u112 112),Z1566,Z1566⟩,⟨Z2589,Z7103,Z2589,Z2589⟩,Z3546⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1758 106),(R Z5813 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2757,Z7314,Z2757,Z2757⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4143 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5189 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7661,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨(R Z2316 u46 46),Z6976,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3385⟩,⟨⟨Z553,(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),Z553,Z553⟩,⟨Z1600,Z5646,Z1600,Z1600⟩,⟨Z2630,Z7167,Z2630,Z2630⟩,Z3596⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1794,Z5853,Z1794,Z1794⟩,⟨(R u62 Z2789 62),Z7408,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R (R (R Z5120 u20 20) u84 84) u112 112),Z873,Z873⟩,⟨Z1833,(R Z6411 u28 28),Z1833,Z1833⟩,⟨(R Z2875 u120 120),Z7478,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4248,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5303,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6870,Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z7737 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R (R Z4806 u76 76) u112 112),Z387,Z387⟩,⟨Z1427,(R Z5489 u112 112),Z1427,Z1427⟩,⟨(R (R Z2451 u109 109) u112 112),Z7037,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3447⟩,⟨⟨(R Z651 u109 109),(R Z4996 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5719 u102 102) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2658,Z7241,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4004 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R (R Z5146 u20 20) u84 84) u102 102),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1865 u104 104),Z6732,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2942 57),Z7540,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z266,Z4507,Z266,Z266⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,Z6894,Z2194,Z2194⟩,⟨Z3317,(R Z7764 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z436,(R (R Z4855 u76 76) u102 102),Z436,Z436⟩,⟨Z1490,(R (R Z5533 u102 102) u107 107),Z1490,Z1490⟩,⟨(R u121 Z2541 121),Z7071,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z5059 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5790 u107 107) u109 109),Z1712,Z1712⟩,⟨Z2706,Z7276,Z2706,Z2706⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4088 u78 78) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1051,Z1051⟩,⟨(R u40 Z1925 40),Z6762,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3019 57),Z7606,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4655 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5403 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,Z6935,Z2259,Z2259⟩,⟨Z3353,Z7827,Z3353,Z3353⟩⟩,⟨⟨Z518,(R (R Z4887 u76 76) u112 112),Z518,Z518⟩,⟨(R Z1578 u23 23),Z5583,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7124,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3563⟩,⟨⟨Z770,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z770,Z770⟩,⟨Z1768,(R (R Z5819 u109 109) u112 112),Z1768,Z1768⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7333 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5218,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7677,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,Z5448,Z1375,Z1375⟩,⟨Z2402,Z6990,Z2402,Z2402⟩,Z3412⟩,⟨⟨Z561,(R (R (R Z4915 u20 20) u78 78) u84 84),Z561,Z561⟩,⟨Z1604,(R (R Z5672 u107 107) u109 109),Z1604,Z1604⟩,⟨Z2635,Z7190,Z2635,Z2635⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R (R Z5098 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z5871,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2826 56),Z7436,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1837 40),Z6471,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7495,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4328 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5322 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6878,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3232 u64 64),(R Z7741 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4822 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5502,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2461,Z7044,Z2461,Z2461⟩,Z3456⟩,⟨⟨Z663,(R (R Z5007 u78 78) u102 102),Z663,Z663⟩,⟨(R u1 Z1668 1),(R (R Z5728 u102 102) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2663,(R Z7251 u28 28),Z2663,Z2663⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4024 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u104 104),Z6740,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2948 57),Z7572,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z270,(R Z4548 u102 102),Z270,Z270⟩,⟨(R u57 Z1245 57),(R (R Z5367 u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2206,Z6899,Z2206,Z2206⟩,⟨Z3321,Z7770,Z3321,Z3321⟩⟩,⟨⟨Z452,(R (R (R Z4869 u76 76) u107 107) u112 112),Z452,Z452⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5538 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7078,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,(R (R Z5796 u107 107) u112 112),Z1735,Z1735⟩,⟨(R (R Z2718 u84 84) u120 120),Z7282,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R (R Z5178 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1977,Z6782,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7621,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4676,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5422 u107 107),Z1355,Z1355⟩,⟨(R Z2264 u42 42),Z6948,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3372,Z7851,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4900 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1584,(R Z5604 u102 102),Z1584,Z1584⟩,⟨Z2613,(R Z7134 u28 28),Z2613,Z2613⟩,Z3569⟩,⟨⟨Z777,(R (R (R Z5084 u20 20) u84 84) u90 90),Z777,Z777⟩,⟨Z1777,(R Z5834 u109 109),Z1777,Z1777⟩,⟨(R Z2771 u125 125),(R Z7359 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4164 u20 20) u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5247 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6842 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7708,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R (R Z5457 u102 102) u112 112),Z1379,Z1379⟩,⟨Z2406,(R Z6998 u28 28),Z2406,Z2406⟩,Z3422⟩,⟨⟨Z602,(R (R (R Z4920 u20 20) u78 78) u84 84),Z602,Z602⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5679 u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2643,Z7196,Z2643,Z2643⟩,Z3615⟩,⟨⟨(R u1 Z830 1),(R (R Z5103 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1819 40),Z6031,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2833 56),(R Z7447 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3942 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,(R Z6547 u28 28),Z1848,Z1848⟩,⟨(R u56 Z2891 56),(R Z7512 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1202 56),(R (R Z5332 u90 90) u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6886,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3255,(R Z7748 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4842 u76 76) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5514 u112 112),Z1461,Z1461⟩,⟨Z2507,Z7054,Z2507,Z2507⟩,Z3471⟩,⟨⟨Z705,(R (R Z5023 u78 78) u107 107),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5734 u102 102) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7256 u28 28),Z2668,Z2668⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R (R (R Z4051 u20 20) u78 78) u84 84),Z35,Z35⟩,⟨Z969,(R (R (R Z5164 u20 20) u84 84) u107 107),Z969,Z969⟩,⟨Z1879,Z6745,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4600 u107 107),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u121 Z1277 121),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R Z6907 u28 28),Z2213,Z2213⟩,⟨Z3326,Z7785,Z3326,Z3326⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4874 u76 76) u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1557,(R Z5558 u107 107),Z1557,Z1557⟩,⟨Z2576,Z7089,Z2576,Z2576⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R (R Z5071 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1746 106),(R (R Z5801 u107 107) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2735,(R Z7297 u28 28),Z2735,Z2735⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4131 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R (R Z5183 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6795,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3033 57),(R Z7646 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,Z5429,Z1361,Z1361⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6957,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3378⟩,⟨⟨Z547,(R (R (R Z4906 u20 20) u78 78) u84 84),Z547,Z547⟩,⟨Z1592,(R Z5626 u109 109),Z1592,Z1592⟩,⟨Z2623,Z7154,Z2623,Z2623⟩,Z3589⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5089 u20 20) u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1789,(R Z5843 u112 112),Z1789,Z1789⟩,⟨(R u62 Z2781 62),Z7387,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩⟩,⟨⟨⟨Z159,(R (R Z4184 u20 20) u84 84),Z159,Z159⟩,⟨(R Z1125 u118 118),(R Z5262 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u40 Z2035 40),Z6852,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7720,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1386,(R Z5463 u102 102),Z1386,Z1386⟩,⟨Z2415,Z7010,Z2415,Z2415⟩,Z3428⟩,⟨⟨Z615,(R Z4954 u78 78),Z615,Z615⟩,⟨Z1637,(R Z5688 u112 112),Z1637,Z1637⟩,⟨Z2647,Z7211,Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1824 40),Z6245,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2862,Z7457,Z2862,Z2862⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5115 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1829 40),Z6327,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2872 u120 120),Z7475,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4224 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R Z5284 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6863,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7729,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4799 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R Z5482 u109 109),Z1391,Z1391⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7025,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3443⟩,⟨⟨Z625,(R (R Z4991 u78 78) u102 102),Z625,Z625⟩,⟨(R (R Z1655 u94 94) u128 128),Z5698,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2655,Z7232,Z2655,Z2655⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R (R Z5142 u20 20) u84 84) u102 102),Z917,Z917⟩,⟨Z1859,Z6723,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z261,(R Z4469 u102 102),Z261,Z261⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6891 u28 28),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7755 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z5525 u112 112),Z1484,Z1484⟩,⟨(R u57 Z2521 57),Z7067,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3495⟩,⟨⟨(R u7 Z716 7),(R (R Z5041 u78 78) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5749 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z7270,Z2694,Z2694⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4068 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u23 23),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6755,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4636 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5396 u90 90) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2250,Z6926,Z2250,Z2250⟩,⟨Z3341,Z7812,Z3341,Z3341⟩⟩,⟨⟨Z514,(R (R Z4883 u76 76) u112 112),Z514,Z514⟩,⟨Z1569,(R Z5571 u112 112),Z1569,Z1569⟩,⟨Z2590,Z7112,Z2590,Z2590⟩,Z3547⟩,⟨⟨Z754,(R (R (R Z5076 u20 20) u84 84) u90 90),Z754,Z754⟩,⟨(R Z1761 u102 102),(R Z5816 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2758,Z7316,Z2758,Z2758⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R (R Z4144 u20 20) u84 84),Z87,Z87⟩,⟨Z1080,(R (R Z5197 u90 90) u102 102),Z1080,Z1080⟩,⟨(R u7 Z1996 7),Z6823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7667,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨(R Z2318 u46 46),Z6980,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3386⟩,⟨⟨Z555,(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),Z555,Z555⟩,⟨Z1601,(R (R Z5656 u102 102) u112 112),Z1601,Z1601⟩,⟨Z2631,(R Z7178 u28 28),Z2631,Z2631⟩,Z3606⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z5095 u20 20) u84 84) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1797,Z5856,Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R Z7413 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z5121 u20 20) u84 84),Z882,Z882⟩,⟨Z1834,Z6425,Z1834,Z1834⟩,⟨(R Z2876 u120 120),Z7483,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4256 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5309,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7738 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4807 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5493 u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7038,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3451⟩,⟨⟨Z653,(R Z5000 u78 78),Z653,Z653⟩,⟨Z1659,(R (R Z5720 u102 102) u107 107),Z1659,Z1659⟩,⟨Z2659,Z7242,Z2659,Z2659⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z943 u23 23),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1866 u104 104),Z6733,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2944 57),Z7546,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z267,(R Z4532 u102 102),Z267,Z267⟩,⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,⟨Z3318,(R Z7766 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R Z4857 u76 76) u102 102),Z440,Z440⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5534 u102 102) u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7072 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R (R Z5060 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R (R Z5791 u107 107) u109 109),Z1718,Z1718⟩,⟨(R (R Z2714 u84 84) u120 120),Z7279,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4092 u78 78) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1053,Z1053⟩,⟨(R u40 Z1928 40),Z6764,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3020 57),Z7612,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4665 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5414 u90 90),Z1341,Z1341⟩,⟨Z2260,(R Z6936 u28 28),Z2260,Z2260⟩,⟨Z3355,Z7828,Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R Z4888 u76 76) u112 112),Z519,Z519⟩,⟨(R Z1579 u23 23),Z5592,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2610 u122 122),(R Z7128 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3564⟩,⟨⟨Z771,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),Z771,Z771⟩,⟨Z1770,(R (R Z5822 u109 109) u112 112),Z1770,Z1770⟩,⟨(R (R Z2767 u118 118) u125 125),Z7337,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R Z5224 u102 102),Z1092,Z1092⟩,⟨(R u71 Z2019 71),(R Z6839 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),(R Z7691 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨Z2403,(R Z6992 u28 28),Z2403,Z2403⟩,Z3413⟩,⟨⟨Z564,(R (R (R Z4916 u20 20) u78 78) u84 84),Z564,Z564⟩,⟨Z1605,(R (R Z5673 u107 107) u112 112),Z1605,Z1605⟩,⟨Z2637,Z7191,Z2637,Z2637⟩,Z3611⟩,⟨⟨(R u1 Z819 1),(R (R Z5100 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),Z6005,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2827 56),Z7437,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5130 u20 20) u84 84) u109 109),Z897,Z897⟩,⟨Z1838,Z6509,Z1838,Z1838⟩,⟨(R u56 Z2885 56),(R Z7502 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5328 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6879,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3233 u64 64),(R Z7742 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4838 u76 76) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5505,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u40 Z2463 40),Z7047,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3458⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5008 u78 78) u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5731 u102 102) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6741,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z271,(R (R Z4592 u107 107) u109 109),Z271,Z271⟩,⟨(R u57 Z1248 57),(R (R Z5368 u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,⟨Z3322,Z7776,Z3322,Z3322⟩⟩,⟨⟨Z454,(R (R Z4870 u76 76) u107 107),Z454,Z454⟩,⟨(R Z1499 u125 125),(R Z5541 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2550 121),Z7079,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1738 u42 42),(R (R Z5797 u107 107) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2719,Z7287,Z2719,Z2719⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4120 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z5179 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6783 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3030 57),Z7637,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4680,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5424 u112 112),Z1358,Z1358⟩,⟨Z2267,(R Z6949 u28 28),Z2267,Z2267⟩,Z3373⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4903 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1586,(R Z5619 u107 107),Z1586,Z1586⟩,⟨Z2617,Z7139,Z2617,Z2617⟩,Z3570⟩,⟨⟨Z779,(R (R (R Z5086 u20 20) u84 84) u90 90),Z779,Z779⟩,⟨Z1782,(R Z5837 u109 109),Z1782,Z1782⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7360 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4168 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5251 u112 112),Z1108,Z1108⟩,⟨(R u40 Z2031 40),(R Z6844 u28 28),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3106,Z7712,Z3106,Z3106⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1381,(R Z5458 u102 102),Z1381,Z1381⟩,⟨Z2407,(R Z6999 u28 28),Z2407,Z2407⟩,Z3424⟩,⟨⟨Z605,(R (R Z4940 u78 78) u90 90),Z605,Z605⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5680 u109 109) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7198,Z2644,Z2644⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6209,Z1820,Z1820⟩,⟨Z2836,(R Z7449 u28 28),Z2836,Z2836⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5136 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,Z6713,Z1852,Z1852⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7514,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4352,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5333 u90 90) u112 112),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6887,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3256,(R Z7750 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z421 65),(R Z4843 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z5515,Z1464,Z1464⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),(R (R Z5024 u78 78) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5737 u102 102) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),Z7259,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z1023,Z1023⟩,⟨Z1893,Z6749,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4608 u107 107),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6911,Z2242,Z2242⟩,⟨Z3327,Z7786,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4875 u76 76) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1559,(R (R Z5559 u109 109) u112 112),Z1559,Z1559⟩,⟨Z2581,Z7091,Z2581,Z2581⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R (R Z5072 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1752 106),(R Z5802 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2738,Z7301,Z2738,Z2738⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4132 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R (R Z5185 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z7648 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4739 u76 76) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R Z6961 u28 28),Z2308,Z2308⟩,Z3380⟩,⟨⟨Z548,(R (R (R Z4907 u20 20) u78 78) u84 84),Z548,Z548⟩,⟨Z1594,(R Z5632 u112 112),Z1594,Z1594⟩,⟨Z2625,Z7156,Z2625,Z2625⟩,Z3591⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5090 u20 20) u84 84),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1790,(R Z5846 u112 112),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7400,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4188 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5264 u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6856,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7721,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4778 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R (R Z5474 u107 107) u112 112),Z1387,Z1387⟩,⟨Z2418,Z7016,Z2418,Z2418⟩,Z3430⟩,⟨⟨Z618,(R (R Z4958 u78 78) u109 109),Z618,Z618⟩,⟨Z1638,(R Z5689 u112 112),Z1638,Z1638⟩,⟨Z2648,(R Z7217 u28 28),Z2648,Z2648⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R (R Z5109 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1825 40),Z6269,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2865,Z7458,Z2865,Z2865⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R (R Z5116 u20 20) u84 84) u102 102),Z859,Z859⟩,⟨(R u40 Z1830 40),(R Z6363 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2873 u120 120),Z7476,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4232,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5285 u109 109) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6865,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7734 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4801 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R Z5487 u109 109),Z1392,Z1392⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7026,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3445⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4993 u78 78) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5701,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2656,(R Z7238 u28 28),Z2656,Z2656⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3992 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5143 u20 20) u84 84) u102 102),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1860,Z6725,Z1860,Z1860⟩,⟨(R u57 Z2940 57),(R Z7525 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z263,(R Z4488 u112 112),Z263,Z263⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5355 u90 90) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6892,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7756 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4853 u76 76) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5527,Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5752 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z7272,Z2695,Z2695⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4076 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u23 23),(R (R (R Z5171 u20 20) u84 84) u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6758,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4644 u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5397 u90 90) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2251,Z6928,Z2251,Z2251⟩,⟨Z3351,Z7813,Z3351,Z3351⟩⟩,⟨⟨Z515,(R (R Z4884 u76 76) u112 112),Z515,Z515⟩,⟨(R Z1574 u23 23),Z5576,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2602,(R Z7118 u28 28),Z2602,Z2602⟩,Z3548⟩,⟨⟨Z758,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z758,Z758⟩,⟨Z1765,(R (R Z5817 u109 109) u112 112),Z1765,Z1765⟩,⟨Z2761,(R Z7322 u28 28),Z2761,Z2761⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4146 u20 20) u84 84) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5211 u102 102),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),Z7674,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z334,(R (R (R Z4754 u20 20) u76 76) u84 84),Z334,Z334⟩,⟨Z1372,(R Z5445 u107 107),Z1372,Z1372⟩,⟨(R Z2320 u46 46),Z6986,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3388⟩,⟨⟨Z557,(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),Z557,Z557⟩,⟨Z1602,(R Z5657 u102 102),Z1602,Z1602⟩,⟨Z2632,Z7182,Z2632,Z2632⟩,Z3608⟩,⟨⟨Z811,(R (R Z5096 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1813 u107 107),Z5859,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2792 62),Z7417,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z5122 u20 20) u84 84),Z884,Z884⟩,⟨(R u40 Z1835 40),Z6427,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2877,Z7484,Z2877,Z2877⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4308 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5315 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z6872,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,(R Z7739 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4814 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5494,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),Z7041,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3452⟩,⟨⟨Z654,(R (R (R Z5003 u78 78) u102 102) u107 107),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5724 u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7244,Z2660,Z2660⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z958,Z958⟩,⟨(R Z1867 u104 104),(R Z6738 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2946 57),Z7561,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R Z4535 u102 102),Z268,Z268⟩,⟨(R u57 Z1239 57),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,⟨Z3319,(R Z7767 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z443,(R (R Z4858 u76 76) u102 102),Z443,Z443⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5535 u102 102) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7073,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩,⟨⟨(R u7 Z725 7),(R (R Z5061 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R (R Z5792 u107 107) u109 109),Z1724,Z1724⟩,⟨(R (R Z2715 u84 84) u120 120),Z7280,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4096 u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1054,Z1054⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z7619,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4668 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,Z5419,Z1352,Z1352⟩,⟨Z2261,Z6940,Z2261,Z2261⟩,⟨Z3357,Z7837,Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4889 u76 76),Z531,Z531⟩,⟨Z1580,Z5597,Z1580,Z1580⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7131 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3566⟩,⟨⟨Z774,(R (R (R Z5082 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨Z1771,(R Z5828 u109 109),Z1771,Z1771⟩,⟨(R (R Z2769 u118 118) u125 125),Z7347,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5227 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),(R Z6840 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7699,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1377,Z5453,Z1377,Z1377⟩,⟨Z2404,(R Z6995 u28 28),Z2404,Z2404⟩,Z3415⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4917 u20 20) u78 78) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1606,(R Z5674 u107 107),Z1606,Z1606⟩,⟨Z2640,(R Z7192 u28 28),Z2640,Z2640⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R (R Z5101 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6007,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2830 56),Z7438,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5131 u20 20) u84 84) u112 112),Z909,Z909⟩,⟨Z1846,Z6511,Z1846,Z1846⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7506,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4340 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5329 u90 90) u102 102),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6884,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3234 u64 64),(R Z7744 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4840 u76 76) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨(R u40 Z2472 40),Z7049,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3469⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5011 u78 78) u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R (R Z5732 u102 102) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2666,(R Z7254 u28 28),Z2666,Z2666⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,Z6742,Z1873,Z1873⟩,⟨(R u121 Z2956 121),Z7582,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4595 u107 107) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1274 121),(R (R Z5372 u90 90) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6902,Z2210,Z2210⟩,⟨Z3323,Z7781,Z3323,Z3323⟩⟩,⟨⟨Z461,(R (R Z4871 u76 76) u107 107),Z461,Z461⟩,⟨Z1553,(R Z5553 u107 107),Z1553,Z1553⟩,⟨Z2560,Z7081,Z2560,Z2560⟩,Z3521⟩,⟨⟨(R u71 Z740 71),(R (R Z5067 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1740 106),(R (R Z5798 u107 107) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2722,Z7293,Z2722,Z2722⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4124 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z5181 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6787,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3031 57),Z7641,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨(R Z2268 u42 42),Z6953,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3375⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1588,(R Z5620 u107 107),Z1588,Z1588⟩,⟨Z2619,Z7141,Z2619,Z2619⟩,Z3572⟩,⟨⟨Z780,(R (R (R Z5087 u20 20) u84 84) u90 90),Z780,Z780⟩,⟨Z1787,(R Z5838 u112 112),Z1787,Z1787⟩,⟨(R u62 Z2777 62),Z7364,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R (R Z4172 u20 20) u84 84),Z141,Z141⟩,⟨Z1114,(R (R Z5259 u102 102) u107 107),Z1114,Z1114⟩,⟨(R u40 Z2032 40),(R Z6845 u28 28),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3117,Z7714,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5459 u102 102),Z1384,Z1384⟩,⟨Z2412,(R Z7000 u28 28),Z2412,Z2412⟩,Z3425⟩,⟨⟨Z609,(R (R (R Z4941 u78 78) u90 90) u102 102),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5686 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z7204,Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6211,Z1822,Z1822⟩,⟨Z2842,(R Z7451 u28 28),Z2842,Z2842⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,Z6715,Z1853,Z1853⟩,⟨(R u56 (R u40 Z2897 40) 56),Z7515,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4356,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5339 u90 90),Z1210,Z1210⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6888,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3257,(R Z7751 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),(R Z4847 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),Z5516,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),(R Z7058 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3488⟩,⟨⟨(R u7 Z710 7),(R (R Z5028 u78 78) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5739 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),Z7261,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4056 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1028,Z1028⟩,⟨Z1894,Z6750,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4617 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6913,Z2247,Z2247⟩,⟨Z3328,Z7791,Z3328,Z3328⟩⟩,⟨⟨Z499,(R (R (R Z4876 u76 76) u109 109) u112 112),Z499,Z499⟩,⟨Z1560,(R Z5562 u109 109),Z1560,Z1560⟩,⟨Z2582,(R Z7097 u28 28),Z2582,Z2582⟩,Z3531⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1753 106),(R Z5806 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2741,Z7303,Z2741,Z2741⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4136 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5186 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6802,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),(R Z7649 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4744 u76 76) u78 78) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5434 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,Z3382⟩,⟨⟨Z550,(R (R (R Z4908 u20 20) u78 78) u84 84),Z550,Z550⟩,⟨Z1597,(R Z5637 u112 112),Z1597,Z1597⟩,⟨Z2626,Z7160,Z2626,Z2626⟩,Z3593⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z5091 u20 20) u84 84) u102 102),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1791,(R Z5849 u112 112),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7405,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3829⟩⟩,⟨⟨⟨Z163,Z4196,Z163,Z163⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5278 u107 107) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6857,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R Z3121 u122 122),Z7722,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4787 u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,(R Z5475 u107 107),Z1388,Z1388⟩,⟨Z2425,Z7018,Z2425,Z2425⟩,Z3433⟩,⟨⟨Z620,(R Z4967 u78 78),Z620,Z620⟩,⟨Z1640,(R Z5691 u112 112),Z1640,Z1640⟩,⟨Z2649,Z7221,Z2649,Z2649⟩,Z3635⟩,⟨⟨(R u65 Z851 65),(R (R Z5110 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6271,Z1826,Z1826⟩,⟨Z2866,Z7468,Z2866,Z2866⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32269 ok32269)
