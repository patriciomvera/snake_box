import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s26632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117004865827602472) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 9371999948313946046548) (lf 97318390292621) (lf 97318390292621)) (node (lf 69825364451415) (lf 1071965575314260038) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416630936) (lf 936849886690279432) (lf 12416630936) (lf 12416630936)) (lf 9076870068535266164902) (lf 3342703)) (node (node (lf 117657945956498) (lf 131956428636256) (lf 117657945956498) (lf 117657945956498)) (node (lf 1477224663142137864) (lf 828753600833699860) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 811091) (lf 112155286896651)) (node (node (lf 10805805208) (lf 981896874993221704) (lf 10805805208) (lf 10805805208)) (node (lf 14430134467) (lf 1071944679626932256) (lf 14430134467) (lf 14430134467)) (lf 3227907) (lf 8265060162915189489688))) (node (node (node (lf 1597603) (lf 16107536496) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 8412724223781565628506) (lf 7449600047) (lf 7449600047)) (node (lf 1843423) (lf 127557308121156) (lf 1843423) (lf 1843423)) (lf 3260747)) (node (node (lf 2214731785) (lf 17047175294) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719070564040734) (lf 6051198665889813790732) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 13355938164155175485482) (lf 3473785)) (node (node (lf 10805780631) (lf 139654620758136) (lf 10805780631) (lf 10805780631)) (node (lf 1053962173263995074) (lf 1044926383081701398) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8523800663) (lf 1053959967663112203)) (node (node (lf 12013887651) (lf 1144037459110920264) (lf 12013887651) (lf 12013887651)) (node (lf 12618104419007622332438) (lf 891813892429758502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301) (lf 136349911810088))) (node (node (node (lf 11074117765) (lf 112161729380424) (lf 11074117765) (lf 11074117765)) (node (lf 12282388643) (lf 9371999954911015813216) (lf 12282388643) (lf 12282388643)) (lf 15772475619) (lf 3424599)) (node (node (lf 10403111059) (lf 125358016593996) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (lf 69826438291503) (lf 116558702215179)) (node (node (lf 10404368998033136959498) (lf 8486421108292781178934) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1712331) (lf 828753601236353050) (lf 1712331) (lf 1712331)) (lf 25233924214) (lf 10470227992)) (node (node (lf 56627600613411) (lf 9371900864724097204300) (lf 56627600613411) (lf 56627600613411)) (node (lf 15101255833) (lf 936842186350690346) (lf 15101255833) (lf 15101255833)) (lf 3326231) (lf 16644276344))) (node (node (node (lf 10201669764) (lf 1035951071141085280) (lf 10201669764) (lf 10201669764)) (node (lf 101717107859607) (lf 828750301493461000) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 3391845)) (node (node (lf 702645114753925252) (lf 125358687682646) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1630279) (lf 101164465553420) (lf 1630279) (lf 1630279)) (lf 202317723713584) (lf 15704342535)) (node (node (lf 87971467526284) (lf 139650460008520) (lf 87971467526284) (lf 87971467526284)) (node (lf 12396644407632368042000) (lf 828755800662294560) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1720444884026638398) (lf 117657945423896)) (node (node (lf 1333091880732508196) (lf 9371999943915899535436) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1558297154224209946) (lf 1044949474571059248) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408169) (lf 13690830888)))) (node (node (node (node (lf 155659) (lf 1144042956669141032) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 8855419057754612645974) (lf 96768634470540) (lf 96768634470540)) (node (lf 140202833862875) (lf 999913478834339920) (lf 140202833862875) (lf 140202833862875)) (lf 3195205)) (node (node (lf 112161729912964) (lf 139650191573046) (lf 112161729912964) (lf 112161729912964)) (node (lf 136351858475160) (lf 855758700554993672) (lf 136351858475160) (lf 136351858475160)) (lf 136905372803301) (lf 3457393)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (node (lf 12175328511995280900106) (lf 891813891221798932) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2023651) (lf 981896874993221643)) (node (node (lf 123156108116120) (lf 1144026463994478664) (lf 123156108116120) (lf 123156108116120)) (node (lf 8043744303020015894674) (lf 828753601907441700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3449251) (lf 8265105198911463276568))) (node (node (node (lf 1409359877) (lf 100067101442102) (lf 1409359877) (lf 1409359877)) (node (lf 7583703081) (lf 9371954915616207143002) (lf 7583703081) (lf 7583703081)) (node (lf 15101206689) (lf 8191291226307494019142) (lf 15101206689) (lf 15101206689)) (lf 3457357)) (node (node (lf 5436088337) (lf 14630469704) (lf 5436088337) (lf 5436088337)) (node (lf 17047216314) (lf 828743704692031500) (lf 17047216314) (lf 17047216314)) (lf 129207851638955) (lf 3219847)) (node (node (lf 88520954912905) (lf 1008908583326974006) (lf 88520954912905) (lf 88520954912905)) (node (lf 42336231399437) (lf 101165136642070) (lf 42336231399437) (lf 42336231399437)) (lf 17114800375) (lf 1026940568519524363)) (node (node (lf 55528088969251) (lf 1080990361923141704) (lf 55528088969251) (lf 55528088969251)) (node (lf 14967038151) (lf 127555698212902) (lf 14967038151) (lf 14967038151)) (lf 3244303) (lf 12215091254))) (node (node (node (lf 188423) (lf 139649520484424) (lf 188423) (lf 188423)) (node (lf 837769598262853778) (lf 8855491123045232099428) (lf 837769598262853778) (lf 837769598262853778)) (lf 15772442787) (lf 3440987)) (node (node (lf 14161240211) (lf 139651667968076) (lf 14161240211) (lf 14161240211)) (node (lf 1017928978064261315) (lf 7305604284502109274124) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 13503584176538450182190) (lf 1409035)) (node (node (lf 120409073868947) (lf 9371900852629469298742) (lf 120409073868947) (lf 120409073868947)) (node (lf 1663175) (lf 891813891624452122) (lf 1663175) (lf 1663175)) (lf 2040055) (lf 10200875032)) (node (node (lf 88859811120685952419553286) (lf 8855401037858544992332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16711852185) (lf 855785096081817648) (lf 16711852185) (lf 16711852185)) (lf 3244315) (lf 1053954473460580428))) (node (node (node (lf 1245321) (lf 1144039661221429348) (lf 1245321) (lf 1245321)) (node (lf 105015642841239) (lf 1044925282630533128) (lf 105015642841239) (lf 105015642841239)) (lf 128108608643239) (lf 3359079)) (node (node (lf 954848893111279748) (lf 136353804124246) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12027736542807803314182) (lf 999900281742016524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194345) (lf 17046683659)) (node (node (lf 6375612447) (lf 1144026468021420108) (lf 6375612447) (lf 6375612447)) (node (lf 131956429430988) (lf 828759099197227040) (lf 131956429430988) (lf 131956429430988)) (lf 140204310388927) (lf 126454038577176)) (node (node (lf 1342097980609806346) (lf 8043744303011894837332) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 122610245001371) (lf 936853188446388286) (lf 122610245001371) (lf 122610245001371)) (lf 3244331) (lf 15301640232)))) (node (node (node (node (lf 548883) (lf 13691617356) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 8855446079352376918102) (lf 3288719399) (lf 3288719399)) (node (lf 17114587351) (lf 1071978769453793374) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 385035) (lf 14362820694) (lf 385035) (lf 385035)) (node (lf 105015911211163) (lf 127552476184584) (lf 105015911211163) (lf 105015911211163)) (lf 136355549880550) (lf 3359091)) (node (node (lf 18143619751945) (lf 131956831289446) (lf 18143619751945) (lf 18143619751945)) (node (lf 15772262603) (lf 7674755343157132083220) (lf 15772262603) (lf 15772262603)) (lf 1859763) (lf 1144026463994478603)) (node (node (lf 2886000675) (lf 1008923970718318664) (lf 2886000675) (lf 2886000675)) (node (lf 1531270608053633044) (lf 855785095276511268) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761) (lf 9371927857734559154200))) (node (node (node (lf 2483134469) (lf 112162669690956) (lf 2483134469) (lf 2483134469)) (node (lf 16107577516) (lf 9371981937213971415130) (lf 16107577516) (lf 16107577516)) (node (lf 6913040483) (lf 1044957172897398858) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 1812111379) (lf 15704342600) (lf 1812111379) (lf 1812111379)) (node (lf 4228259873) (lf 7453151215494289850380) (lf 4228259873) (lf 4228259873)) (lf 129207784521898) (lf 3408255)) (node (node (lf 12416393365) (lf 1116994974384062518) (lf 12416393365) (lf 12416393365)) (node (lf 1495239061920104460) (lf 1071957876451164182) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114783975) (lf 1026943867054456843)) (node (node (lf 94569074278532) (lf 1117024657037197384) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430036119) (lf 999890383050145830) (lf 14430036119) (lf 14430036119)) (lf 3195157) (lf 14228357204))) (node (node (node (lf 22541666164741) (lf 1080980470345105492) (lf 22541666164741) (lf 22541666164741)) (node (lf 11437512784544503578662) (lf 5903588682303826657288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 195719848542244) (lf 3342687)) (node (node (lf 10182981044251920580612) (lf 125358553464916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 7453205258689818394636) (lf 46734412161093) (lf 46734412161093)) (lf 17114734831) (lf 1523723)) (node (node (lf 88521223397525) (lf 9150593966940080570422) (lf 88521223397525) (lf 88521223397525)) (node (lf 1958087) (lf 1071957876719599642) (lf 1958087) (lf 1958087)) (lf 16712016057) (lf 11543969816)) (node (node (lf 15436406946) (lf 8855446073854818779212) (lf 15436406946) (lf 15436406946)) (node (lf 136353804877976) (lf 999900284157935664) (lf 136353804877976) (lf 136353804877976)) (lf 3211553) (lf 1117015863360159840))) (node (node (node (lf 614411) (lf 12483739702) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 828759097586614280) (lf 135802505322647) (lf 135802505322647)) (lf 131407143526567) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 126458467762266) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127008023044291) (lf 7453376395475658784780) (lf 127008023044291) (lf 127008023044291)) (lf 16175145169) (lf 1053942375476805643)) (node (node (lf 4228112407) (lf 1053965470590124128) (lf 4228112407) (lf 4228112407)) (node (lf 5704933395) (lf 909828290536620064) (lf 5704933395) (lf 5704933395)) (lf 2089201) (lf 139648178307096)) (node (node (lf 129205167038635) (lf 9150548947436481200212) (lf 129205167038635) (lf 129205167038635)) (node (lf 122060489179290) (lf 108863999754308) (lf 122060489179290) (lf 122060489179290)) (lf 3244337) (lf 16643981352)))) (node (node (node (node (lf 1335429) (lf 15033794656) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 9371972927815693402198) (lf 4228243499) (lf 4228243499)) (node (lf 193520556818512) (lf 7674737351848366751806) (lf 193520556818512) (lf 193520556818512)) (lf 3408201)) (node (node (lf 1140957193) (lf 15436562534) (lf 1140957193) (lf 1140957193)) (node (lf 104466155389082) (lf 1044949471886704648) (lf 104466155389082) (lf 104466155389082)) (lf 1630363545429098570) (lf 3375481)) (node (node (lf 101715094462613) (lf 136355146301546) (lf 101715094462613) (lf 101715094462613)) (node (lf 14698504387) (lf 828750302432985110) (lf 14698504387) (lf 14698504387)) (lf 8121147495) (lf 1144030862041055239)) (node (node (lf 15235063971) (lf 1117012562409111624) (lf 15235063971) (lf 15235063971)) (node (lf 1761367) (lf 828759099599880230) (lf 1761367) (lf 1761367)) (lf 3293449) (lf 11544002600))) (node (node (node (lf 9463472261) (lf 123157785968736) (lf 9463472261) (lf 9463472261)) (node (lf 3691405347) (lf 9372063002007264231514) (lf 3691405347) (lf 3691405347)) (lf 15504023779) (lf 3424597)) (node (node (lf 10134659219) (lf 116561923440716) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (lf 69826572574823) (lf 85772107710471)) (node (node (lf 6789122479188201341064) (lf 1116992771199664182) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13960323274) (lf 999881586957123606) (lf 13960323274) (lf 13960323274)) (lf 16577781943) (lf 1080989262411497483)) (node (node (lf 1026915284114751620) (lf 8486457149184428113996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101255893) (lf 999900283755282474) (lf 15101255893) (lf 15101255893)) (lf 3211543) (lf 15302099044))) (node (node (node (lf 79790579942186610048679940) (lf 1026940573351444570) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 7674476113383164837896) (lf 101717107957927) (lf 101717107957927)) (lf 15571132642) (lf 3473761)) (node (node (lf 86321931657349) (lf 136353669906516) (lf 86321931657349) (lf 86321931657349)) (node (lf 55531042021381) (lf 828755799320117260) (lf 55531042021381) (lf 55531042021381)) (lf 1144046262788374758) (lf 14362001419)) (node (node (lf 720662262378037388) (lf 9372062982216054931510) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 53331750395977) (lf 1044949473094664218) (lf 53331750395977) (lf 53331750395977)) (lf 69826438225983) (lf 12483493912)) (node (node (lf 26940786663461) (lf 9150611993433217990732) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232909905995) (lf 936845484885573680) (lf 52232909905995) (lf 52232909905995)) (lf 3162407) (lf 139649520484392))) (node (node (node (lf 1207006482650996746) (lf 117659958689846) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9076626847213796245654) (lf 1044931879700398088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076870068535266394310) (lf 3244399)) (node (node (lf 118207768879251) (lf 139652607492186) (lf 118207768879251) (lf 118207768879251)) (node (lf 40136939708425) (lf 1044957168736649228) (lf 40136939708425) (lf 40136939708425)) (lf 1085498367650955440) (lf 119859250413579)) (node (node (lf 6509830169) (lf 1117019163908309094) (lf 6509830169) (lf 6509830169)) (node (lf 14698586323) (lf 1071957877122252832) (lf 14698586323) (lf 14698586323)) (lf 1974497) (lf 1008889885857742872)) (node (node (lf 128655344107691) (lf 8634103163766457532500) (lf 128655344107691) (lf 128655344107691)) (node (lf 53332690034775) (lf 15570763844) (lf 53332690034775) (lf 53332690034775)) (lf 3424567) (lf 1008906378532012072))))) (node (node (node (node (node (lf 155653) (lf 1053958868151468072) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 9372062998708729348180) (lf 95119232770189) (lf 95119232770189)) (node (lf 12913288357932669026334) (lf 936859785516154954) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3408193)) (node (node (lf 112711552966797) (lf 128655075131446) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644513974) (lf 999900281473581064) (lf 16644513974) (lf 16644513974)) (lf 9076870067985174806694) (lf 3375473)) (node (node (lf 963870386017198226) (lf 136354475212896) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1663051) (lf 828755799856988180) (lf 1663051) (lf 1663051)) (lf 811059) (lf 123151745351691)) (node (node (lf 123156108116120) (lf 1008918473160097864) (lf 123156108116120) (lf 123156108116120)) (node (lf 14430134419) (lf 1044943975939096608) (lf 14430134419) (lf 14430134419)) (lf 3260675) (lf 8855355973274968883224))) (node (node (node (lf 106663500726404) (lf 16644407416) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450033) (lf 8486511200076538052698) (lf 1450033) (lf 1450033)) (node (lf 15101321377) (lf 1071971067906097220) (lf 15101321377) (lf 15101321377)) (lf 3342667)) (node (node (lf 3288473609) (lf 13690830920) (lf 3288473609) (lf 3288473609)) (node (lf 140200551866551) (lf 6124985642184786214924) (lf 140200551866551) (lf 140200551866551)) (lf 131407411962059) (lf 3506553)) (node (node (lf 101715094462601) (lf 918836590779400246) (lf 101715094462601) (lf 101715094462601)) (node (lf 1679437) (lf 7674611229068567592982) (lf 1679437) (lf 1679437)) (lf 8523800631) (lf 1080981565829988363)) (node (node (lf 15235113123) (lf 1080989262411497544) (lf 15235113123) (lf 15235113123)) (node (lf 14967038163) (lf 909828290939273254) (lf 14967038163) (lf 14967038163)) (lf 3293453) (lf 139648446742568))) (node (node (node (lf 11074183301) (lf 116559775957064) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 9150666047623862812768) (lf 12282388627) (lf 12282388627)) (lf 15504007363) (lf 3490135)) (node (node (lf 12013723795) (lf 128656551526476) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 1044917586317459468) (lf 15235342531) (lf 15235342531)) (lf 110621361578709332567834670) (lf 128653330300939)) (node (node (lf 102814874558611) (lf 8855355989767643299894) (lf 102814874558611) (lf 102814874558611)) (node (lf 1712327) (lf 828755800259641370) (lf 1712327) (lf 1712327)) (lf 25233924214) (lf 1035913686403563544)) (node (node (lf 56628540153895) (lf 8265105227498765598796) (lf 56628540153895) (lf 56628540153895)) (node (lf 16711868569) (lf 999892582073401386) (lf 16711868569) (lf 16711868569)) (lf 3490073) (lf 17046929534))) (node (node (node (lf 10201669764) (lf 1080987067414872160) (lf 10201669764) (lf 10201669764)) (node (lf 135802102669479) (lf 7674566185375712411656) (lf 135802102669479) (lf 135802102669479)) (lf 61029808136231) (lf 3424613)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 56630687899719) (lf 891813890684928012) (lf 56630687899719) (lf 56630687899719)) (lf 1657386792661942320) (lf 15704342539)) (node (node (lf 2214846491) (lf 954875283671515212) (lf 2214846491) (lf 2214846491)) (node (lf 12396716465226405969936) (lf 765699902146953248) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783935) (lf 119856968712216)) (node (node (lf 1333088032240467976) (lf 9150666036628746534988) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1558295504352788506) (lf 104465953226814) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457321) (lf 14362001448)))) (node (node (node (node (lf 286731) (lf 12215222326) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 9150566962934502342742) (lf 95119165653132) (lf 95119165653132)) (node (lf 14967070935) (lf 127557308973136) (lf 14967070935) (lf 14967070935)) (lf 3227973)) (node (node (lf 139275) (lf 1523784) (lf 139275) (lf 139275)) (node (lf 16644513944) (lf 7305766411889671651336) (lf 16644513944) (lf 16644513944)) (lf 1117024664621465828) (lf 3482023)) (node (node (lf 18143619768341) (lf 136354743648356) (lf 18143619768341) (lf 18143619768341)) (node (lf 12175328519691862294538) (lf 127555698065428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2023635) (lf 1008918473160097803)) (node (node (lf 1335331) (lf 1035944469373550664) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 1044926384021225508) (lf 1744981) (lf 1744981)) (lf 3482023) (lf 9371909843336049639448))) (node (node (node (lf 2483101701) (lf 1008906383632629814) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795094032) (lf 8855464095949909688410) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843361) (lf 1044949476047454278) (lf 1843361) (lf 1843361)) (lf 3490125)) (node (node (lf 5436219409) (lf 15033172040) (lf 5436219409) (lf 5436219409)) (node (lf 17047216310) (lf 7010429357724455305228) (lf 17047216310) (lf 17047216310)) (lf 130857656139978) (lf 3416479)) (node (node (lf 101715631349909) (lf 1026922981836488758) (lf 101715631349909) (lf 101715631349909)) (node (lf 44535388872717) (lf 909828289865531414) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791) (lf 1053962166686400523)) (node (node (lf 10773348921001831055364) (lf 1144040757645852744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16577716439) (lf 1071957877524906022) (lf 16577716439) (lf 16577716439)) (lf 3260687) (lf 1523868))) (node (node (node (lf 319495) (lf 1008918478260535372) (lf 319495) (lf 319495)) (node (lf 1499191) (lf 9372026978707803340900) (lf 1499191) (lf 1499191)) (lf 8634112179769926238370) (lf 3473755)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530236715075) (lf 7453178237092054122508) (lf 55530236715075) (lf 55530236715075)) (lf 132507192090855) (lf 116559775957003)) (node (node (lf 102265051635858) (lf 9150548930943806783542) (lf 102265051635858) (lf 102265051635858)) (node (lf 1827019) (lf 936849887898239002) (lf 1827019) (lf 1827019)) (lf 16712130745) (lf 83567715876888)) (node (node (lf 88859811120685952352403462) (lf 8855419052257054507084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16711950489) (lf 101166881472560) (lf 16711950489) (lf 16711950489)) (lf 3277083) (lf 1080976071224852556))) (node (node (node (lf 106507) (lf 1117019162968784998) (lf 106507) (lf 106507)) (node (lf 100617327796375) (lf 828753600028393480) (lf 100617327796375) (lf 100617327796375)) (lf 131407277777095) (lf 3424615)) (node (node (lf 47832447000599) (lf 139652339056726) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504451858438) (lf 127555697999884) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507192074449) (lf 918834384642424839)) (node (node (lf 2080595991) (lf 1144030866067931220) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 855785095008075808) (lf 1728595) (lf 1728595)) (lf 140203773386943) (lf 128653061865496)) (node (node (lf 10994736874783047434250) (lf 8265105231896812109908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410684874907) (lf 999903583229689918) (lf 120410684874907) (lf 120410684874907)) (lf 3309867) (lf 15435874344)))) (node (node (node (node (lf 548899) (lf 14228488276) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 9150593984532266614870) (lf 4228259887) (lf 4228259887)) (node (lf 1144037465621479638) (lf 130857454469230) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260743)) (node (node (lf 385031) (lf 14631256154) (lf 385031) (lf 385031)) (node (lf 102816351084699) (lf 8191246156226359771144) (lf 102816351084699) (lf 102816351084699)) (lf 136355549880548) (lf 3391859)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 120410282221763) (lf 1071984264596013076) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 963886874261880843)) (node (node (lf 11208532131) (lf 1144031961552699464) (lf 11208532131) (lf 11208532131)) (node (lf 186922681532436) (lf 999900283352629284) (lf 186922681532436) (lf 186922681532436)) (lf 3211529) (lf 8855446045267516456984))) (node (node (node (lf 4630618117) (lf 116560716202068) (lf 4630618117) (lf 4630618117)) (node (lf 1966257) (lf 8855491117547673960538) (lf 1966257) (lf 1966257)) (node (lf 7181475939) (lf 1071984268219891786) (lf 7181475939) (lf 7181475939)) (lf 3260753)) (node (node (lf 1812127763) (lf 16107044936) (lf 1812127763) (lf 1812127763)) (node (lf 401441) (lf 7674512144379207122956) (lf 401441) (lf 401441)) (lf 1957999) (lf 3441023)) (node (node (lf 10805780617) (lf 1035927976699035702) (lf 10805780617) (lf 10805780617)) (node (lf 1495237412451287052) (lf 8191210135125922136086) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17114783959) (lf 1053965465221333003)) (node (node (lf 125355869642914) (lf 1144046255204073544) (lf 125355869642914) (lf 125355869642914)) (node (lf 16577650839) (lf 1044957170481479718) (lf 16577650839) (lf 16577650839)) (lf 3227925) (lf 14362574934))) (node (node (node (lf 40134925950981) (lf 981902378054402134) (lf 40134925950981) (lf 40134925950981)) (node (lf 11437512784544503578646) (lf 828739306377019400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1603336999258325028) (lf 3375457)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (node (lf 55530505183301) (lf 7674566187574735667212) (lf 55530505183301) (lf 55530505183301)) (lf 140203773485287) (lf 13690830855)) (node (node (lf 88521223397517) (lf 9371954895824997842998) (lf 88521223397517) (lf 88521223397517)) (node (lf 1958111) (lf 7674701303260138422298) (lf 1958111) (lf 1958111)) (lf 2039993) (lf 1026915283241828376)) (node (node (lf 126456052375714) (lf 9150593979034708475980) (lf 126456052375714) (lf 126456052375714)) (node (lf 136354475983000) (lf 127555698294832) (lf 136354475983000) (lf 136354475983000)) (lf 3244321) (lf 1409064))) (node (node (node (lf 1155085) (lf 12214403126) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 792708305771692040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 127008828350631) (lf 3441003)) (node (node (lf 84023517546408279848181766) (lf 128657491050586) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15503909063) (lf 7674755338759085572108) (lf 15503909063) (lf 15503909063)) (lf 16175145137) (lf 1080963973643681803)) (node (node (lf 6375596055) (lf 1117015865373425760) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 936849888300892192) (lf 6107619411) (lf 6107619411)) (lf 2089185) (lf 1116994972370796568)) (node (node (lf 129205167022243) (lf 8265123246295321624660) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410617757850) (lf 111063023042628) (lf 120410617757850) (lf 120410617757850)) (lf 3309873) (lf 17046683688)))) (node (node (node (node (lf 1597573) (lf 15302230116) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 9371981935014948159574) (lf 7449468971) (lf 7449468971)) (node (lf 193520556818464) (lf 999907975236206660) (lf 193520556818464) (lf 193520556818464)) (lf 3457353)) (node (node (lf 2214731789) (lf 15704997994) (lf 2214731789) (lf 2214731789)) (node (lf 102816283967642) (lf 5534689831825006821388) (lf 102816283967642) (lf 102816283967642)) (lf 1630363545429098538) (lf 3408249)) (node (node (lf 10268893333) (lf 139653681234026) (lf 10268893333) (lf 10268893333)) (node (lf 15772246211) (lf 720658408315027478) (lf 15772246211) (lf 15772246211)) (lf 8121147479) (lf 1144030862041055243)) (node (node (lf 11476983971) (lf 1144034160575987784) (lf 11476983971) (lf 11476983971)) (node (lf 52232641372183) (lf 1044931881713664038) (lf 52232641372183) (lf 52232641372183)) (lf 3326217) (lf 1277992))) (node (node (node (lf 10000343173) (lf 126456320852070) (lf 10000343173) (lf 10000343173)) (node (lf 3691405331) (lf 9371972933313251541088) (lf 3691405331) (lf 3691405331)) (lf 15772459235) (lf 3473749)) (node (node (lf 10403094675) (lf 117661435084876) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 5682272791614206427148) (lf 5033730115) (lf 5033730115)) (lf 62129856897071) (lf 10469310471)) (node (node (lf 1269787) (lf 1144014369366540342) (lf 1269787) (lf 1269787)) (node (lf 114362968260748) (lf 7674755344256643710998) (lf 114362968260748) (lf 114362968260748)) (lf 16577650871) (lf 1080992560946429963)) (node (node (lf 125355869642884) (lf 8634031101774372962380) (lf 125355869642884) (lf 125355869642884)) (node (lf 16711868629) (lf 127555698245674) (lf 16711868629) (lf 16711868629)) (lf 3227927) (lf 15436316774))) (node (node (node (lf 79791760533807327459983364) (lf 1080983768879988826) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 828743704423596040) (lf 105015777091751) (lf 105015777091751)) (lf 127558718603428) (lf 3490145)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (node (lf 97926090784102505085681668) (lf 7453250294686092181516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1974385) (lf 14630469643)) (node (node (lf 87971467575444) (lf 112162668904520) (lf 87971467575444) (lf 87971467575444)) (node (lf 62127843418185) (lf 828753601639006240) (lf 62127843418185) (lf 62127843418185)) (lf 1720444884563640414) (lf 10201137176)) (node (node (lf 22542605918217) (lf 9371972922318135263308) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232909840411) (lf 999895880608284720) (lf 52232909840411) (lf 52232909840411)) (lf 3227943) (lf 12214255656))) (node (node (node (lf 1207006482449645572) (lf 119858981978166) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651826838) (lf 855785093397463048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266394278) (lf 3260783)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535120453641) (lf 1071984264059142156) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 125356808634379)) (node (node (lf 6509830161) (lf 1144040761672581222) (lf 6509830161) (lf 6509830161)) (node (lf 14295916739) (lf 936836688792551456) (lf 14295916739) (lf 14295916739)) (lf 139654621692128) (lf 1080947480969412632)) (node (node (lf 1053944578930204834) (lf 8855464092651374805076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 69825498701915) (lf 130854232637508) (lf 69825498701915) (lf 69825498701915)) (lf 3162431) (lf 119859250413608))))) (node (node (node (node (node (lf 286725) (lf 1035947767908483112) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 8412697199984778100822) (lf 97318390243469) (lf 97318390243469)) (node (lf 123710025195735) (lf 999910180299456586) (lf 123710025195735) (lf 123710025195735)) (lf 3522881)) (node (node (lf 94568470126724) (lf 131953610063926) (lf 94568470126724) (lf 94568470126724)) (node (lf 136351858475160) (lf 127555697967112) (lf 136351858475160) (lf 136351858475160)) (lf 132506789404901) (lf 3408241)) (node (node (lf 117659959230615) (lf 139653010145376) (lf 117659959230615) (lf 117659959230615)) (node (lf 58829979623499) (lf 855785094202769428) (lf 58829979623499) (lf 58829979623499)) (lf 679987) (lf 128649974579211)) (node (node (lf 15033704604) (lf 1026932871938015304) (lf 15033704604) (lf 15033704604)) (node (lf 14698569923) (lf 1044957170078826528) (lf 14698569923) (lf 14698569923)) (lf 3318163) (lf 9150503878454858579992))) (node (node (node (lf 1089541) (lf 17047060606) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 8855446081551400173658) (lf 3288719401) (lf 3288719401)) (node (lf 15101321377) (lf 1071978764487606340) (lf 15101321377) (lf 15101321377)) (lf 3375437)) (node (node (lf 5435957257) (lf 14227767368) (lf 5435957257) (lf 5435957257)) (node (lf 12819316918) (lf 6272559594774731063308) (lf 12819316918) (lf 12819316918)) (lf 131407411962027) (lf 3539321)) (node (node (lf 10268893321) (lf 954865387798429750) (lf 10268893321) (lf 10268893321)) (node (lf 44535388921925) (lf 8191120063133374562326) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 1144031961552699403)) (node (node (lf 8338730055520019054755) (lf 1117018059967332424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134471) (lf 936849888703545382) (lf 14430134471) (lf 14430134471)) (lf 3162383) (lf 1409180))) (node (node (node (lf 738671712145571973) (lf 119858310889544) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12550824099) (lf 9372026976508780085344) (lf 12550824099) (lf 12550824099)) (lf 15504007331) (lf 3359067)) (node (node (lf 14161207443) (lf 131955086458956) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 6272586616372495335436) (lf 14161633475) (lf 14161633475)) (lf 13503521126143666995246) (lf 327691)) (node (node (lf 120407060603027) (lf 9150503894947532996662) (lf 120407060603027) (lf 120407060603027)) (node (lf 1827025) (lf 855785094605422618) (lf 1827025) (lf 1827025)) (lf 3080313) (lf 1116978479696379928)) (node (node (lf 88858040197222780681601030) (lf 8412679180088710447180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16711950549) (lf 8191264189316566958122) (lf 16711950549) (lf 16711950549)) (lf 3162395) (lf 1116992773615976502))) (node (node (node (lf 1122436) (lf 1117015864433901664) (lf 1122436) (lf 1122436)) (node (lf 135802102669463) (lf 1044923083607244808) (lf 135802102669463) (lf 135802102669463)) (lf 13208400242012121219110) (lf 3457381)) (node (node (lf 954846693886673028) (lf 128657222615126) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 56630687883331) (lf 909828289194442764) (lf 56630687883331) (lf 56630687883331)) (lf 1657386792661942320) (lf 16107044875)) (node (node (lf 2214846487) (lf 981896881435787340) (lf 2214846487) (lf 2214846487)) (node (lf 16174948557) (lf 7453250305681208459296) (lf 16174948557) (lf 16174948557)) (lf 17114718399) (lf 123155503644696)) (node (node (lf 1333091880732491784) (lf 9372026965513663807564) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12765570287405265141786) (lf 891817192172601406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522857) (lf 14630469672)))) (node (node (node (node (lf 548875) (lf 1523884) (lf 548875) (lf 548875)) (node (lf 96768634421388) (lf 8412724221582542372950) (lf 96768634421388) (lf 96768634421388)) (node (lf 140202699612375) (lf 1071971072872398928) (lf 140202699612375) (lf 140202699612375)) (lf 3162439)) (node (node (lf 385041) (lf 13691732044) (lf 385041) (lf 385041)) (node (lf 105015911276715) (lf 7674701293364533772296) (lf 105015911276715) (lf 105015911276715)) (lf 1117024664621465828) (lf 3506545)) (node (node (lf 13745439023113) (lf 139653278580836) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758980291) (lf 909808493555908628) (lf 13758980291) (lf 13758980291)) (lf 2023603) (lf 1053954470104891403)) (node (node (lf 2617548835) (lf 1117009263874179144) (lf 2617548835) (lf 2617548835)) (node (lf 186922681647172) (lf 828759099465662500) (lf 186922681647172) (lf 186922681647172)) (lf 3514795) (lf 8265123213309972791320))) (node (node (node (lf 4630585349) (lf 1053942379906416694) (lf 4630585349) (lf 4630585349)) (node (lf 1450156) (lf 9371972930014716657754) (lf 1450156) (lf 1450156)) (node (lf 15101206689) (lf 1044957172628963398) (lf 15101206689) (lf 15101206689)) (lf 3178833)) (node (node (lf 1204243) (lf 15301640264) (lf 1204243) (lf 1204243)) (node (lf 516145) (lf 666609715228344332) (lf 516145) (lf 516145)) (lf 130857656139946) (lf 3359103)) (node (node (lf 10805780629) (lf 1035930181091246134) (lf 10805780629) (lf 10805780629)) (node (lf 1495239061920104516) (lf 999900282413105174) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712130775) (lf 1080983764853276683)) (node (node (lf 125905692565667) (lf 1080992560946430024) (lf 125905692565667) (lf 125905692565667)) (node (lf 14967038103) (lf 855775193229410342) (lf 14967038103) (lf 14967038103)) (lf 3293455) (lf 1278024))) (node (node (node (lf 581639) (lf 1080976072298594380) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 9372063010803357253738) (lf 34638307581975) (lf 34638307581975)) (lf 1876069) (lf 3490139)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 55530505150531) (lf 7674539165976971395084) (lf 55530505150531) (lf 55530505150531)) (lf 16175194347) (lf 128654404042763)) (node (node (lf 119857237680274) (lf 9371909859828724056118) (lf 119857237680274) (lf 119857237680274)) (node (lf 1958091) (lf 999900282681540634) (lf 1958091) (lf 1958091)) (lf 16712130793) (lf 1008889885857480728)) (node (node (lf 127005875298467) (lf 9150566957436944203852) (lf 127005875298467) (lf 127005875298467)) (node (lf 136354475983060) (lf 891813893100847152) (lf 136354475983060) (lf 136354475983060)) (lf 3293467) (lf 1144026466008154188))) (node (node (node (lf 221195) (lf 1117021361992040554) (lf 221195) (lf 221195)) (node (lf 105015642742935) (lf 1044926382142177288) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777063) (lf 3457383)) (node (node (lf 47832447049751) (lf 123159932829786) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027736550504384708614) (lf 7453340366678639755276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194321) (lf 918834384642424843)) (node (node (lf 4228112411) (lf 1144034164602814554) (lf 4228112411) (lf 4228112411)) (node (lf 5839167571) (lf 101165807730720) (lf 5839167571) (lf 5839167571)) (lf 1148553160883421374) (lf 131951596797976)) (node (node (lf 102815948431523) (lf 8412679184486756958292) (lf 102815948431523) (lf 102815948431523)) (node (lf 122060489244874) (lf 127556101013566) (lf 122060489244874) (lf 122060489244874)) (lf 3178801) (lf 15704342568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362706006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 8486529212276024311894) (lf 7449485359) (lf 7449485359)) (node (lf 1843297) (lf 891817184522174526) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 385055) (lf 15033909344) (lf 385055) (lf 385055)) (node (lf 104466155454634) (lf 1044943974328483848) (lf 104466155454634) (lf 104466155454634)) (lf 1925227) (lf 3424627)) (node (node (lf 88520954929301) (lf 139653412798566) (lf 88520954929301) (lf 88520954929301)) (node (lf 129206375243971) (lf 7010456384819777716246) (lf 129206375243971) (lf 129206375243971)) (lf 135255098540210) (lf 981901273039798283)) (node (node (lf 11476967587) (lf 1008926169741606984) (lf 11476967587) (lf 11476967587)) (node (lf 14295916693) (lf 127555698196516) (lf 14295916693) (lf 14295916693)) (lf 3227913) (lf 9371954879332323426328))) (node (node (node (lf 4630683653) (lf 117660227829846) (lf 4630683653) (lf 4630683653)) (node (lf 16107577516) (lf 9150639022727563657306) (lf 16107577516) (lf 16107577516)) (node (lf 6778806339) (lf 1071984269562069086) (lf 6778806339) (lf 6778806339)) (lf 3342673)) (node (node (lf 5570224147) (lf 16643981384) (lf 5570224147) (lf 5570224147)) (node (lf 175926021586976) (lf 8191020978444014092300) (lf 175926021586976) (lf 175926021586976)) (lf 62129856929895) (lf 3473791)) (node (node (lf 12416458905) (lf 1053942375476953142) (lf 12416458905) (lf 12416458905)) (node (lf 1495239061920055308) (lf 909809593067536406) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17114783927) (lf 1080987063388209163)) (node (node (lf 1026915284114751620) (lf 1144050653250650184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211661586583) (lf 7453277332776530870314) (lf 118211661586583) (lf 118211661586583)) (lf 3277077) (lf 14631010394))) (node (node (node (lf 40134926016521) (lf 1008923975818674262) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544503480342) (lf 630578719186059272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 195719848296484) (lf 3408225)) (node (node (lf 117108257235091) (lf 128657088397396) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042054213) (lf 828753600296828940) (lf 55531042054213) (lf 55531042054213)) (lf 16040943847) (lf 13690830859)) (node (node (lf 86322065875085) (lf 9371972910223507357750) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071978771065159878) (lf 8191210137324945391642) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16712016057) (lf 1080958478770372632)) (node (node (lf 15436529831) (lf 9371954907919625748556) (lf 15436529831) (lf 15436529831)) (node (lf 136354475966616) (lf 1071957878195994672) (lf 136354475966616) (lf 136354475966616)) (lf 3277089) (lf 119858310889512))) (node (node (node (lf 1206973497100812292) (lf 112162400469046) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651925158) (lf 7305703361494888349704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726941351) (lf 3457387)) (node (node (lf 84023517546408279781031942) (lf 131956025983066) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 126458200121538) (lf 8191264172823892541452) (lf 126458200121538) (lf 126458200121538)) (lf 132506789224625) (lf 112162668904459)) (node (node (lf 6375858207) (lf 1144037463137697888) (lf 6375858207) (lf 6375858207)) (node (lf 6107586579) (lf 999900283084193824) (lf 6107586579) (lf 6107586579)) (lf 2040049) (lf 918817891968155672)) (node (node (lf 102266125508770) (lf 9150566961834990714964) (lf 102266125508770) (lf 102266125508770)) (node (lf 999919527894007962) (lf 114361557975108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309875) (lf 102266795638824)))) (node (node (node (node (lf 1335443) (lf 15436447846) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 9372026971011221946454) (lf 4228243495) (lf 4228243495)) (node (lf 193520556703776) (lf 127556636950596) (lf 193520556703776) (lf 193520556703776)) (lf 3162443)) (node (node (lf 3288473613) (lf 16107651184) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 5682263784414951669772) (lf 1564735) (lf 1564735)) (lf 1630363545428901930) (lf 3424633)) (node (node (lf 88520954929289) (lf 136355548954736) (lf 88520954929289) (lf 88520954929289)) (node (lf 15772377291) (lf 1044923084546768918) (lf 15772377291) (lf 15772377291)) (lf 8121147447) (lf 1008923970718318603)) (node (node (lf 12013854883) (lf 1026943867054456904) (lf 12013854883) (lf 12013854883)) (node (lf 12618104422856248672326) (lf 855785095410728998) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178765) (lf 112160655638568))) (node (node (node (lf 11074084997) (lf 128655344107626) (lf 11074084997) (lf 11074084997)) (node (lf 1378131176212152338) (lf 9371981940512506298464) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 15369789635) (lf 3490133)) (node (node (lf 12013707411) (lf 119860458373196) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 675616914483101708) (lf 5033746499) (lf 5033746499)) (lf 69826438324327) (lf 1277959)) (node (node (lf 1270031589404983306) (lf 7822338321638029361206) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13758972044) (lf 1044957169407737878) (lf 13758972044) (lf 13758972044)) (lf 2039929) (lf 1144046255204073483)) (node (node (lf 1368103) (lf 8855392030659290234956) (lf 1368103) (lf 1368103)) (node (lf 14430150809) (lf 1071957877793341482) (lf 14430150809) (lf 14430150809)) (lf 3277079) (lf 15704752234))) (node (node (node (lf 79791760605864921497911300) (lf 1117012565899018330) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 828744803935240200) (lf 105015777091735) (lf 105015777091735)) (lf 15369781412) (lf 3514795)) (node (node (lf 117108257235077) (lf 119861129461846) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681079912863791333380) (lf 1044928581433901068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856716849) (lf 15301640203)) (node (node (lf 87971467575436) (lf 131953878499400) (lf 87971467575436) (lf 87971467575436)) (node (lf 62128917192781) (lf 7674593220167616217120) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563640382) (lf 112160387203096)) (node (node (lf 26940786663433) (lf 9371981929517390020684) (lf 26940786663433) (lf 26940786663433)) (node (lf 1558297154224275530) (lf 127555160539184) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711) (lf 1523752))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 101164197117960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8781695141208057757862) (lf 3285391)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120437257) (lf 828744804740546580) (lf 44535120437257) (lf 44535120437257)) (lf 974931) (lf 128655343566859)) (node (node (lf 10625756950164884619280) (lf 1117021362931564650) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295916691) (lf 999887084515262496) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 1143997876692123672)) (node (node (lf 128655344099490) (lf 9150611997831264501844) (lf 128655344099490) (lf 128655344099490)) (node (lf 53332690034719) (lf 936857586492899398) (lf 53332690034719) (lf 53332690034719)) (lf 3244351) (lf 139650460008488))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111592) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 8486484176279750525014) (lf 96768634470564) (lf 96768634470564)) (node (lf 15101321435) (lf 127556906319946) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 112160656171140) (lf 136351656640566) (lf 112160656171140) (lf 112160656171140)) (node (lf 136351858475160) (lf 1071957875511640072) (lf 136351858475160) (lf 136351858475160)) (lf 136904835916005) (lf 3441009)) (node (node (lf 117659959222418) (lf 128658162139236) (lf 117659959222418) (lf 117659959222418)) (node (lf 12175256454401242972170) (lf 101165002424340) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1666396739890462770) (lf 139646433034251)) (node (node (lf 15033704600) (lf 1117004865827602504) (lf 15033704600) (lf 15033704600)) (node (lf 14698569875) (lf 1071984265401319456) (lf 14698569875) (lf 14698569875)) (lf 3350935) (lf 8043744270026546003992))) (node (node (node (lf 872488965) (lf 102266796605494) (lf 872488965) (lf 872488965)) (node (lf 7583703087) (lf 9150593986731289870426) (lf 7583703087) (lf 7583703087)) (node (lf 1843409) (lf 130857453862980) (lf 1843409) (lf 1843409)) (lf 3391821)) (node (node (lf 3288604689) (lf 14362001480) (lf 3288604689) (lf 3288604689)) (node (lf 139650796044470) (lf 6493920523659648335884) (lf 139650796044470) (lf 139650796044470)) (lf 131407411765419) (lf 3187075)) (node (node (lf 12416393367) (lf 981886985562701878) (lf 12416393367) (lf 12416393367)) (node (lf 44535388921869) (lf 855785094336987158) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575) (lf 1008926169741606923)) (node (node (lf 1351717) (lf 1053968763756265544) (lf 1351717) (lf 1351717)) (node (lf 14430134423) (lf 999900283486847014) (lf 14430134423) (lf 14430134423)) (lf 3211535) (lf 11544002632))) (node (node (node (lf 73735) (lf 123156845822024) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 9372063005305799114848) (lf 12550824083) (lf 12550824083)) (lf 15772442819) (lf 3391835)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 693631312992616460) (lf 15235375299) (lf 15235375299)) (lf 13503584177088541540398) (lf 1409031)) (node (node (lf 120409073885339) (lf 9150539923744552026166) (lf 120409073885339) (lf 120409073885339)) (node (lf 1958097) (lf 101165405077530) (lf 1958097) (lf 1958097)) (lf 16712130793) (lf 94568200863768)) (node (node (lf 88859811084653856798556166) (lf 8634040108973627719756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101239449) (lf 1044957170749915178) (lf 15101239449) (lf 15101239449)) (lf 3195163) (lf 136349911810120))) (node (node (node (lf 10201669764) (lf 1080989266438127716) (lf 10201669764) (lf 10201669764)) (node (lf 105015642841255) (lf 828752500516749320) (lf 105015642841255) (lf 105015642841255)) (lf 128108608643271) (lf 3506533)) (node (node (lf 954848892909928580) (lf 131955757547606) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027664485213765386246) (lf 936849886958714892) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 202317723467824) (lf 16643981323)) (node (node (lf 4228128799) (lf 1080976073238118476) (lf 4228128799) (lf 4228128799)) (node (lf 16175079633) (lf 1044928582776078368) (lf 16175079633) (lf 16175079633)) (lf 17114587327) (lf 125354526933016)) (node (node (lf 1400875) (lf 9372062994310682837068) (lf 1400875) (lf 1400875)) (node (lf 122610245066907) (lf 909831590682116158) (lf 122610245066907) (lf 122610245066907)) (lf 3195179) (lf 15033172008)))) (node (node (node (node (lf 286739) (lf 1409096) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 8486511197877514797142) (lf 3288719403) (lf 3288719403)) (node (lf 17114587355) (lf 127558248497246) (lf 17114587355) (lf 17114587355)) (lf 3211591)) (node (node (lf 253963) (lf 14228602964) (lf 253963) (lf 253963)) (node (lf 105015911276699) (lf 999873890375729160) (lf 105015911276699) (lf 105015911276699)) (lf 136355080093924) (lf 3539313)) (node (node (lf 18143619768329) (lf 128658296356966) (lf 18143619768329) (lf 18143619768329)) (node (lf 14698520779) (lf 936830091722784788) (lf 14698520779) (lf 14698520779)) (lf 1859795) (lf 1080976068271767563)) (node (node (lf 2885984291) (lf 981902372551442504) (lf 2885984291) (lf 2885984291)) (node (lf 186922681647124) (lf 1044931881579446308) (lf 186922681647124) (lf 186922681647124)) (lf 3383707) (lf 9150566928849641881624))) (node (node (node (lf 1409392645) (lf 12483657800) (lf 1409392645) (lf 1409392645)) (node (lf 16107577516) (lf 9150621008329054142554) (lf 16107577516) (lf 16107577516)) (node (lf 1859683) (lf 8781650087062056714310) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 1543675923) (lf 15435874376) (lf 1543675923) (lf 1543675923)) (node (lf 516129) (lf 7305577262904345001996) (lf 516129) (lf 516129)) (lf 130857655943338) (lf 3383707)) (node (node (lf 10268876937) (lf 1053944579600760886) (lf 10268876937) (lf 10268876937)) (node (lf 12248998395249496195084) (lf 127555698081814) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130743) (lf 1144034160575987723)) (node (node (lf 125905692565637) (lf 1144042956669141064) (lf 125905692565637) (lf 125905692565637)) (node (lf 16577650887) (lf 936839987327434790) (lf 16577650887) (lf 16577650887)) (lf 3326223) (lf 13691486284))) (node (node (node (lf 1122313) (lf 1117004869317623884) (lf 1122313) (lf 1122313)) (node (lf 11437260579116744491030) (lf 5460866824533992112136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 195719848542276) (lf 3318163)) (node (node (lf 1243006692703223812) (lf 123159530176596) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 55531042021443) (lf 8191048000041778364428) (lf 55531042021443) (lf 55531042021443)) (lf 16175194343) (lf 12214255627)) (node (node (lf 119859250946194) (lf 9150566945342316298294) (lf 119859250946194) (lf 119859250946194)) (node (lf 1827015) (lf 127555698114586) (lf 1827015) (lf 1827015)) (lf 2040041) (lf 1143997876691861528)) (node (node (lf 12215181474) (lf 8634085144969901506636) (lf 12215181474) (lf 12215181474)) (node (lf 123159665344664) (lf 936849889374634032) (lf 123159665344664) (lf 123159665344664)) (lf 3326235) (lf 1035951070067343456))) (node (node (node (lf 352267) (lf 1144046258291196016) (lf 352267) (lf 352267)) (node (lf 135802505322663) (lf 828755799051681800) (lf 135802505322663) (lf 135802505322663)) (lf 128108608413863) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 125358956118106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14430036163) (lf 936825693676273676) (lf 14430036163) (lf 14430036163)) (lf 16175194289) (lf 1008906378532012043)) (node (node (lf 6375596059) (lf 1035951072080609376) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 891813892027105312) (lf 6107603027) (lf 6107603027)) (lf 2089209) (lf 136349643374616)) (node (node (lf 129204227498147) (lf 8634040113371674230868) (lf 129204227498147) (lf 129204227498147)) (node (lf 122060489244826) (lf 1071961177267748926) (lf 122060489244826) (lf 122060489244826)) (lf 3211569) (lf 16107044904)))) (node (node (node (node (lf 1204357) (lf 14631141466) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 8634103164865969160278) (lf 3154468903) (lf 3154468903)) (node (lf 53332689952801) (lf 936853181466968126) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 9961448981879765155846) (lf 15302344804) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 104466155454618) (lf 8191291192222633558024) (lf 104466155454618) (lf 104466155454618)) (lf 61030076604459) (lf 3252619)) (node (node (lf 84122774184073) (lf 131957099724906) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314784459) (lf 8191048005539336503318) (lf 129207314784459) (lf 129207314784459)) (lf 8523817079) (lf 1080980466318344203)) (node (node (lf 12013838499) (lf 1080983764853276744) (lf 12013838499) (lf 12013838499)) (node (lf 14295908500) (lf 828755801064947750) (lf 14295908500) (lf 14295908500)) (lf 3260681) (lf 9150638986443679940632))) (node (node (node (lf 4630814725) (lf 119859251085402) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 9372026973210245202010) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 3391829)) (node (node (lf 3422773267) (lf 17046683720) (lf 3422773267) (lf 3422773267)) (node (lf 1597507) (lf 1044916486805815308) (lf 1597507) (lf 1597507)) (lf 69826572574827) (lf 3506559)) (node (node (lf 12416393353) (lf 1080963973643829302) (lf 12416393353) (lf 12416393353)) (node (lf 114912724082829) (lf 936831191234412566) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975) (lf 1144037459110920203)) (node (node (lf 125355399856260) (lf 8412670172889455689804) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076798001593970114710) (lf 855785095679164458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391) (lf 15033663584))) (node (node (node (lf 40134926082057) (lf 1026938374328189014) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091763) (lf 7453115184498247565320) (lf 105015777091763) (lf 105015777091763)) (lf 128108474425509) (lf 3440993)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 7453232280287582666764) (lf 55531042086981) (lf 55531042086981)) (lf 17114718443) (lf 14227767307)) (node (node (lf 88521223348365) (lf 9371981917422762115126) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712209) (lf 7674755346455666966554) (lf 1712209) (lf 1712209)) (lf 2089087) (lf 100065759117336)) (node (node (lf 126456052375714) (lf 8855464088253328293964) (lf 126456052375714) (lf 126456052375714)) (node (lf 1794139) (lf 891809487940780080) (lf 1794139) (lf 1794139)) (lf 3227941) (lf 123156845821992))) (node (node (node (lf 9887797105876965343236) (lf 116560447045686) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 7674638242969750470664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805189808295) (lf 3506539)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (node (lf 44535120453701) (lf 8781559983183671934988) (lf 44535120453701) (lf 44535120453701)) (lf 16174948529) (lf 116560715481099)) (node (node (lf 1318945) (lf 1144039662160953444) (lf 1318945) (lf 1318945)) (node (lf 14430150867) (lf 127555698163744) (lf 14430150867) (lf 14430150867)) (lf 2040033) (lf 981868287690866712)) (node (node (lf 128654404575394) (lf 9150593983432754987092) (lf 128654404575394) (lf 128654404575394)) (node (lf 1826911) (lf 122058139484228) (lf 1826911) (lf 1826911)) (lf 3359031) (lf 981884780365135912)))) (node (node (node (node (lf 1597587) (lf 15704883306) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 9372062999808240975958) (lf 7449468967) (lf 7449468967)) (node (lf 15101321425) (lf 999913472794427460) (lf 15101321425) (lf 15101321425)) (lf 3195211)) (node (node (lf 5435957261) (lf 16644522104) (lf 5435957261) (lf 5435957261)) (node (lf 8523341879) (lf 5903624713299868942348) (lf 8523341879) (lf 8523341879)) (lf 1630361895557480490) (lf 3449251)) (node (node (lf 101715631349911) (lf 139654083887216) (lf 101715631349911) (lf 101715631349911)) (node (lf 129207314768067) (lf 828753600967917590) (lf 129207314768067) (lf 129207314768067)) (lf 8523800679) (lf 1026938369496236043)) (node (node (lf 15235080355) (lf 1117015860944044104) (lf 15235080355) (lf 15235080355)) (node (lf 12618104422856248672278) (lf 101166210383910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195149) (lf 123155772080168))) (node (node (node (lf 10000375941) (lf 136351925502072) (lf 10000375941) (lf 10000375941)) (node (lf 12550856883) (lf 9150639026026098540640) (lf 12550856883) (lf 12550856883)) (lf 15369789603) (lf 3359063)) (node (node (lf 14161191059) (lf 123158993305676) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 7453160222693544607756) (lf 13624729795) (lf 13624729795)) (lf 61030076833839) (lf 1277963)) (node (node (lf 1270064574955216906) (lf 8043699250522946633782) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 13960323212) (lf 1071984264730230806) (lf 13960323212) (lf 13960323212)) (lf 25233924214) (lf 85772107841560)) (node (node (lf 30239321546787) (lf 9150539935839179931724) (lf 30239321546787) (lf 30239321546787)) (node (lf 16711950551) (lf 7453340383171314171946) (lf 16711950551) (lf 16711950551)) (lf 3293463) (lf 16107405424))) (node (node (node (lf 79791760605869320014209030) (lf 1026943871886327904) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802505339063) (lf 828747002958528520) (lf 135802505339063) (lf 135802505339063)) (lf 15571132580) (lf 3375461)) (node (node (lf 117108525670533) (lf 123159664394326) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 855785093665898508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 202317723713616) (lf 15435874315)) (node (node (lf 86321998758028) (lf 136351925076040) (lf 86321998758028) (lf 86321998758028)) (node (lf 62128917192777) (lf 8781397864592202580000) (lf 62128917192777) (lf 62128917192777)) (lf 1720444884563509310) (lf 116558433779736)) (node (node (lf 26940786647049) (lf 9150639015030982262860) (lf 26940786647049) (lf 26940786647049)) (node (lf 1558297154224275482) (lf 7674737344151785357360) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863) (lf 589864))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (node (lf 136901614297241) (lf 891813890416492552) (lf 136901614297241) (lf 136901614297241)) (lf 9076843046387410583718) (lf 3309935)) (node (node (lf 100065759912082) (lf 128657893703776) (lf 100065759912082) (lf 100065759912082)) (node (lf 1477224663142154308) (lf 828750302298767380) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 974899) (lf 131953878499339)) (node (node (lf 123705863938201) (lf 1144050657277231224) (lf 123705863938201) (lf 123705863938201)) (node (lf 14698602707) (lf 127554086797344) (lf 14698602707) (lf 14698602707)) (lf 3195139) (lf 7822338305145354944536)) (node (node (lf 97318390292645) (lf 8634112170965712289876) (lf 97318390292645) (lf 97318390292645)) (node (lf 69825498701911) (lf 127556637884486) (lf 69825498701911) (lf 69825498701911)) (lf 3277119) (lf 125351037042728))))))
set_option maxRecDepth 524288 in
private def p26632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d400a46a985720ba22b5c56b0555168e03a85a303d51a9e2b282aa8baf175c2f4469f8076018234bc65b08311a561b782d1071909ee29d827484e709cc286827a8d2301ac65f41bb809606ea0e4c04b039115f6026857c8d17029468c468180e2331233fc06b19f517ee02185fa8cfb059468f467582ca3432337c16519650176023805c80b3011c02c405b808e016a02fc04700bd04f6036813c838b012c0e2407b80d601ea0a0c06d02810ba602682e880eb01ac03a430980e20c22173c04d05cd0bb602682ec85d70134175413f80da04fa0e5c04b0395071e02581c681eb012407a40f1809203c2079c04901e503be02480ee860f01c4183407780d601da03cc06b00f107ae03781ea861701c4185466b8d3e1a52331c69f0cd5190634f86408bf31a7c2fc465d8d3e198a313c6ab0c4d160634b85808baf1a5c2eb45b38d2e16ca30ec6a71995181e353861c8c0b181c30245e58c0e179232dc65d0cb5193632e864c8c871974321463d8cba18f2315c65d0c5519b634586748cd31a2c33646298d1618a230dc68b0c35199634586648a0f1abc28346518d5e19ba327c6af0cd1180630086808c6b180432846098c0218d211ec64f047917d6327867e8bab19f42ea457f8d5215fa2c1c6a90c11141e3488506847b17d411e40158b0600522c0c581002915fe2bf80149a4f00e40304c638086318a66ec03919b934962238022823b047407f45ff880217fc15045fd8b7617f2691c37f07e52cae5d1824d165534861ff88528c47180431141178076045a2e2c59d0d4e171268fc0af021603ba2d5c0f70195025e2d5809699ef012c67b4d1d823a040400b8cdc822f045c03045b58cfa16d268dc60d0b21161602380710b0a3452685c3490905331615e8d0a8393072404b461f8c1e1846354861e8b53025c66280f08b4b025c2d285a90d4e1a5c2c8861100b6001c1734d1985fa0d8268ac047057a345268bc0471a2b0bec1744d119a22025a689c62d06c532c665880969a2316a42ca805c8b5f16bc04b4d0f8ab20a82686c047021e03c2685c497061534262ca86309997169404b41bb8376071a2ffc5ff012d1a4e35586930a0d330e27a82328be316542f84cb3821e02840ee82110b7d177e26d82328b7f011c2df864f0bbe07140078005196516fe02385990b7e332a0e4ccc3039117fe2d5867d0bfd33de059816b00de093409e8cf71a0f16ec2e445eb8c9e17aa682c3ad0201182e34b860a9a0706dc680c1950411185e30086168bb3176404b4cff8082080c67ec1950361169e2d38096996b025c65a813c9977064c65d4cdb8086336a095c12b051533ee023809900ea016c67cc5950b4133de05980ee99eb0dcc1fc83de99e70fe451d4cf186de0e320f4c06f03d133be0f085e30d41168e2f5864f0b4533b6102822c99d7145c1fd8ca08bc71a2c2f14ce98aaa0a1a64ec36f193916362c6863c99cf31ac20d4ce58d62191e355864699c7106c63585428d3b1a7c34e45ad8b5a025a670c6430cba1ada31bc6ab0c6d337e29083ff0abd1ab635786ad1929337608e806099b7064c0d84cd9807a019a2edc6970bb5165634b859499af012404b8cc501e93356214818680c700ec031459f8d52167a2f6c5ed0455179e35485e69987330c2ed4cbf812e01dc2ecc5a50d4e16722c3c0390076057a2c2c617012e161c2d7457d8bb2177c2be85850b22185465f4cd38b52025a65fccbf00b9334634b8610999f0af41cd82ec999b02cc6604ccb80b2000c0774cc9807a01922f7c59f0d5217ba663ccc5012d330666080968b771a5c2dd4cc58b76330e34b85a8998316ac62f80ee8be716142f94cbf800e0ba22dbc6a70b6d32f608480609977096c0e745cb8cfa172a65cc6a70bb1171e35485c6996f06540fe460d8d4e183265ac5c70d52169a658ccb10b59177605c80fe8b7b16f433e85dc996703bc02c85b70d4e16422d8c6a90b6132c60e28caf8b0a177a656c6b10ce31aac33841bb8bbe025c2c285ac836706cc00c81ba995703040a745ed812e17b435385a49953064c0e74ca783260742344c6b509c2162e2c586888b13162434e8544994b006c01081b099470d5c19c4c4b8a2e312a650c35f18d9327e0ce819f0a2932761c78c9b8c7a150c2c6c58d0d45163e2c786ac993303ec13c4c978a3214fa64ac5170abd163e2c786990a85324e1af84189923145c2a14c8f98ba008a646c639071d322e0ca804103693226291855e8bef1abc2fb4c87883218dc3558654990b05dc06d815a99070dcc1ef4c8186de0e3a129c0eb04a531fe0e182508d2b1a5428346398d3e18e22e1c58d0b851916357864498fb1914357869898f716242fc82528c7f1abc31f4c79852e0a6412281f698ef068c0fb4c758a4e31ce075839e98e3156c26f8c6f8d5a1abc3414c6d8a7e1064635c69d0d3e195a634c36d0719319e0cb81950535319614d819503ed318e05e80e08bf7038400e81b682531a9c2fd40638252018a630c61318bf19f42de4c5d832e066428a4c5b8aaa04d41ea4c59825a0f5262bc19b03e931562a0845118a71a6c330c6ab0cc1314618283e2989f02fc064815a989b145c24184b3189715042ae8c498d32311e35786ac988b146c2a14c4381920532620c51d0a8530fe1bd837d004530f61fc8c3b86e60f7261cc1c303c130de1ad835f13a5) (q (ReplayFast.packedGroup 6 0x14642188e490a81396e2318e5a9d730bdc54b4eb78caa107275ac58f0ab53ace2a9828a9d63379429f4e03836211722f5c1e90bd6380a757c2f918413ab61b78e929d5715c41554c119822301424b8bb89d5305cc1cd80f0983b307417e8c2a9b0f146c1ce86431b0d3a9e0178ea5813601da751c53b04f93a862d985c88b8b00d42e24e9f88b23a7628783968cdf09343374e9b8872116274cc6a10a893a5e0c681c48b1b16342a24e9589720a7c6fd4e938b1a0e32748c19103751ab63568c909d1f051c72c4e8d96e60bec5b74e8b87aa399e74083d294db399c5364e8989261244240c43908b911f6240850908f93a1e594810f16d93a165fc82f917fd3a0e17c8bf4851f0a3c1244e8186ee0e5a73fc5170ab539f618b84aa9cf7020c19f4a9185ee2a4273cc135030d39de15e83069ceb09f428983b69a3334640684e7385ee29f2738cd4714fd354600980051aa139be14f8bea9cdb00b402d82dd0b06164a735c431089d39a60758a5c9a8f0bec17e8bf0985b354c03b4b198572351a2f8c5f104552bfe2c182da95fb042c52e45bd8b7a043c0888afc8b7b2bfc0868b1881eb072c2de80f497672ecc616846318691a5e2af86970d6d399e0ec8a789ccb051c0ad4b8d83ba076c5c64e63887211fa730c1dd1799397e71c8d8c800f165c30982fb05ce001c02d457d894e12a423c41c78afa071a72ec1fd1cb308fc14b4d0d8762049408045c5813e05bc1ed8d0d0b8a396272dc21f038d396605881409caf327c0e74e5587b60502687c1750442343a729c3811ca30b1c28a4115822a0402727c217039503a60aa80e89a870c3c6a14e4d82ba058405d814e9c9719b43254e498d3619842274e4786ee391629d85149c870b54720c433089d38fe1bf83ed06920eda71ec2d3089d38ee1fd8e3b0a0213f424c8cad0ab538ee1fd8dc91c5d38e616a8db49c6f0c5c19e4e358c56199a719c311067538c6213833e9c5f0fec1ee4e2d896a10dc24c4e2b81060822714c22309c130065fd8a8705f23002713ca6b173e0be45d04e25834e1142711c65d0d0d2b061ad84de957b388c56083251579388e1938329166d388610b861c9c3f311c2ae4e1d8c7a0e3270dc30518793866259855c9c2f10cc2284e15860a0f72129c52704a5384e182849e9c230de41f94e0f8b16137a63dcc7b0d6538363518c409c170fec1ef4cf9804e33e2335c66b0d6538260cd81d0834306840d185149c0f0914702c51503460a6a701c06f041e16b230fc2bd05da187c18542eb88c60baa700c21d02ea334a6ffc32506562bb26fec201011137ee28f855c9bf307fc6fbc19503e937d6575802f16151ab635686989be710cc62a4df186de0f7a6f7c4551bdb314c2a04deb86fe362a6f4c43308a5379e19383251559095612a82889bcb13846f1c58b0d41378631c867295ef2bdc17344ff99ca0f7a12ac577030d093e12784ff04a9377e1ed83069bbb010c0724ddb82d602cc09e45a9809216a2683c16b027a341c0784dd98886375e29c85148bdf17bc1154dd583a200640324dd38182041a663c165198e03ca6e8c2910549373e14881f49b9b126c6e5c29d03ce0a526e4c64d0d6e192c33684b7093213ec2ad4dc7847e0a526e2c08302c1370e21884509b830db41c7414b86da052a6dfc3ff19be106c6dec65b0d6d052e66f838f0c721aca074c0bb0295038e074801701c536ee25b855c9b2336441994db98c520cca6dbc3fb083536d631b8661089e14041c64db385ae0cca6d8c40107c936be1bc83969af7020c6bd4dad810636ae0a3815e9b5303ec6d3c53b076d369629d82769b4736446cb4da187fe106a6cfc50f08b136761fb8c949b3714ec07d82769b3307c414d4d97896e12726cac43b0955364e18b83ec9b2319443124d8f8c6e0ffc6c6c6550831362e0a383ee9b130fec1f04d878d46150a646cc8d0c91361634d85429b07037c1cb4d81887e35fe21e80229afb0e3c0668d7b82c20cfc0bb8357083935e61bc83ec9aef01c4037849c9aeb0dcc1f24d7383e212b26b8c13102b535be21d845a9adb07c414a4d6b8c52192a6b4c07100d60cc26b3c07100de35626b2c49f1ac714fc6b0c69d0ce50cc61ae83309abf33d46aec6491ab71a742a14d598866127a6abc36f07c53556299856c96ab012c30a8cd1195e334c00581c6966701c430e4b17802e06c258acb1502d62cca58acb17162a05cc5aa4b1782e205b40ba8b16966705bc0b68b329aa7167c3074d5185d2346c02e4d4f80920e6c6678c6101e935360178049013601d433e8d4b8b6e16726a4c4410955351e01682f905d22bde68d805a95e32bdc2318af09a8b00e4043411d818204726a1c40b1a830dfc1f645d180ea17440be41b98a2a3174011843d037134fe1d681068b47085c0c885a29a7b027c0198d0c996301b4025821d02da32c2216c157085934ee2248d249a730b0c160851496572cac5f3442d885a062269bc66b0c920f7269ac36f07b934ce27982329a63009c17e832b19f3016c67c80769a5f10ec22c4d2d8af208ca695c21b19a5175e15481eb855608fc14d41ab831e07ac2eb81aa9a530ae417345d18b3e1742138c27104d2145268fc0cf1a3316cc2d04d13804e02642d14d0d865601da67dcc5d036d332e1cd80f4998b18746894cbf98ce06c2659c25d05491abe1d681048d57) (ReplayFast.packedGroup 6 0xb5c2804faf8a6e11e27d6c23f1bb13dc67b8891a9f57144c14b4f9f8fd61fcc3f684bd1bf53b860a383ef1dc20e1c16281ed0af2008c03e815f02ba03640c34f3f98fa3b8c0f5cf9f0ae231f479f81ea9f5324844898f4f11693cfe7cf85710af215d418783491e7e05327d2c57907993e7e63e830f052a0a64123814c9f3b05340f54f9b82760f827cbc14d05350cde19b84f704113db614181389e6f14cc28a4f338a6e120a24ecf770939358e06b8022893b07b47d28c3f1f36358c7cb849d0af215cc71883c704063e7c22e824708720a5c14e87bd0f821f0c7a48c4a893b358c7cb81ed1e6e3e947cd83491e661ef42bd87bf07a607b461f839703ce0c0c06a8023058e117422c8203067e12441ab8f6d09663d7c24e4f978a9e117c1018fa29e6f3e9461f839706920ef47cf80b9076e0d042848f969e6707b47d28c3f072e15c42ba8f9d07a603547994d6383ce0c0c3de8f370af215cc2bb8d629f4f10041ee4f378f7a3e9c18781e706061edc3dc8d590f6a19dc79b87b29f4f3e6c0f68fa5187e0d241de8f9f1f3a14cc1db80b9072d3e960408fa386820cfa7cec3bd1f3a3e7a7d0c08106ca0cfa7cfc0e1072d3e761a482471b4e3da27cdc1ed061e3e4c61f830f072e3e6605d814c9f2f1174101833e9eff100475a4d638f821f0c6b18f7e9f2b0fe46504a0587fe2812799c023058e3cca7c9c01702993e461e380bb01c13e3e744845e9f1b14f42bd4f8b8c8e36327c4c36f1afb020c6be4f87992e245263ecf7718f93e1673d822306ae378a7c1c4271cf535962198d649afb35f42a24f81892211627bfc49f086624346cb89089efb19443414f7b8a460a7c2ae4f7989f614fa7bbc3411cf53dae1518f6a9afb1a6c35186370cb635f26bdc36f1c5e192432386390caa35f2646ce2f191a191c06686551af531f663e87aa9ed714d42b64f4b8a6210e42414f398a62120a63ec30f03ce0c0c79c8f4b18fa3daa7abc8cd1eae23527bacd5d1c5d3c467ac8f110d653c5e336829d1e2d3dce060814c9ee30a7c4414f6f994222c263ec7bd0f8215cc0f683030f7e1ed43db8f6f0a6614d43d987a9187a31f46204f6f8692079c181834d0ada0a8c3d48c410d3619c4716849f0f7610bc7b6c531090615b415181ce9ed71ef43df87c31b2e12dc33686710d6a1a143e085170aba0ab42704f6985560a5a646ce2f06de32327abcf5711b53d9e6cb8d638a2e358a7b2c5890ce537866f0838e9e973ce41878f4a9ec70a7409d82969e9715dc2b783031e961ef27b0c4871d353d7e3388f5d8d0a137a7adc55514c130be2008c2e9eb3147c25c855a9eaf235c71d88ce9eab370c27081d908c93d4e1af88b09e971edc7a587c29ea314ac23c4c2f85c630ba7a7c4bd18013d365e78b69082e2f424d4c4b7097a26a27a5c7b51c761efa4f4c3fb07fe27a2348c03300961a42729c2c5003e14b41db8e53047e03fa7a4c4b7097a244279cc30f1e7138be1b78e2e9e8f23cc47f8919123628fe1b78a3f1c5d3d161c6839d05ee10627a1c3830a293ce618683651e713d061db80f907a93ce62ba81ed060615c42bc833f01023ce40114a0f8802283a79fc2ab079a369e1c180fd1b4d3cf625e8c4a9e7736d434d4f39848e3ce414b829d0f6e1ed43e08f2d0f853bf677e87b69e7304ec3d887c30f6a1f046ab8a3f8a2e357251aca35147d3cde3268c3c9e6b13dc19f4f3388b21174798c2031e5128d61fd8a349e5f311c7774f2d87f61ab2795c4591e5313c419f4f278c8a194a792c01b036d3c8e3228d569e43107463585449e3f065422e4f1d992214fc28d88ea935b18f43518c90934f269c4d64f1b896e312a2c7c5170b1e337a78ccd97096e19b478bc6b50ab93bde2198ef718813c566248c409e2706bc22e4f118d3a3242128c523053e0942787c4b91bf5331e0248cc68943145c25e84371ac61282786c69b19213c2e6b08c969e1338e4783c69b0a893c162a485149e070acc20e4f018a660f32280cd850c6e19c41c68501093d3bfe72187ac9dfb05e43a04efb833607f24bac0bb01cd09460e1825092df25bc25e89749df3244425e891e9def358424f45d181361742003c0a5000d38060258e009a9f05cc6a74585814a161260ec357183938ee25b8e3a9cab05bc72a4d078166341a77ac02f00e936c61b98db09a63027c6984ef3843207a2667c04d199d19fe013867e9de304cc0344d0d81823432777c29f191119f6024867c98ef00e403244a5894a31da76fcedf010d3bb60448eeb803207da774c437093d071e23181c69dcf14041f14ee5828e0fc2771c1471dc30fbc289829a9dbf006c01f8daf06413b761ae84188e4301c43908c3d0e553b6e0a38ec09db308fc13a465d8cba114276bcd5d18793b56315868c8b4b007400b81b680031694000800d15ed3b4e0c981d288ff144423f4de389ce378c2a24d518a2609e20e3cd51038d393e0c88e4e9da3010c0734ecf980e304c24b8bba9d9b0b5c6f44c1d85f630724d5c9a7135612d44d749a7897212dc4d34ecb8a7210e423c4ec9853607fc6324ec7824a349a762c18d043a0712761c1ef04153b061bc83ee9d7f11140114eb58a2e3ad2183c2bb064a0c1a75ec19b03ed3aee06483eb029d34b62238315095517e669681868a0707c410342518972157435985f90cc6094428184649c93))) (q (ReplayFast.packedGroup 6 0xfec65689131f6a3eb4729890b110e143429b88e9187a192c326866d0d6e35646e58c88866f0c340f58f17093a0cdc73d87c09e2f0c344114e0781b60f4a5bdc94f053e28e2509c539088a1452250c40107f6284a186c5710af235941868321058e0b14010834d06820d240f583030942381c1cb80db030e2dec7858f171f5a394c7bbc53707a53c5e28b88fd11e21da41fd8ecb82f2338a5bdc8c9120a1dc40bc88b705a60d645bd4e0786420b1c162801f00420d341a48303029a1f0c78587bb1f5a3f5472944a19aca0c3419082c5069a0d041a481eb09420e5c06680db030e381c76588ef11f61d9c1fd8179083631ae6358c909d97145c1818ecb0a7e1a6c35186710b8618e447e88af0ed21fac0bc811380ae044a703c8c9120a1dc40bc88b706b20a2c5b944a19aca0c34190801f1f3a1f0c2508fb50f7112860f3830309421eea186c5711aca0c3400e83651c0e07b473d8f9c9c0f0c341b281eb0f4a0914412834d06920cfc7bb8e070a16143c78b881c9f2f3af414a4e07872e055463c8e07055614e440e4f1789063c5c75e8c7c9eef0c0c7854f178a1e142c7ee430d861a3ddc0f58d65061a3e8461f8349060612747cb8433072e3c5c3e18f0b0f76324434d86610ce2114424c81a70966081c27981cf08f93e5e3e187b906063ed4648869b0ce218e43dd4f17847e3e5c05d829a861b07ac3d2830d1fe20d0440d88251fde30fc1818f0b0a2e10cc40e8d8306920c0c19f839701ae055401182c71fe612cc24c8f1718f13fce7f4850d1ca53fc611f83411fd23fb461f8fef80fe0cfa7f6c33f1fd705541cb4fe983ee0a6a186c3411eea3fa419f823f00fe0c327f4c3411dd63dd419f829b00fe3f9e0a180229fcb0d6420c4fe3974a07745404fe1866e39ea7efc23f1c8d3f760e68482941b10045064fdb8b4a3e727e1c511052935960f58edb0f8235940f58edb06063ed42b887bb1e161f0a77bc5370a2935966b281eb1db61e926b2c30f1ac93b7e1a684f89acb07ac76d87c103d63b6c2b887c31aca0d242b883030f7210cc78587a90f763b7c15582950a1a14441228fc31ca53b7e18181e71ded35960f58edb0ae21f0c11f851703d60de47d98edb06061ee478587bb0a723eb428a844500463b7c7ec820b03ce35927ecc3791faf010c1cb4f6387f619243598d8918a73d8c64a41eb98a623542ba81ea9f5f08fc29785149eeb3ebc0fb4f47919a236c46788d307f632b263ec2ab05290c3618680230556091c14a43919bda39020f5c5790ae20e4462988cd119e236c1fd81eb06920c0c1a68ecb195a234a0f5cc53119e0e4446688db07f6236428b830311a210cc65688d31e8e204c0f58c7d0106082c0d38c549e8f0e4462988cd11b60fec19082c51f5a236c43b82ab053e0a0c5f54cad8c7232b47494c538ae2314a70ec2d51c8638743334ecd86da282a729c1cf0905314e2ba8c529af70f0c7294c538af20e4462983031e8d314e2ba85790722314c6bd8349069a3b2c41283031d993d1614e8dc69d9b205c40c8e2f07f628fc32689130d6e3a4e25e851f0ab535ee6bd8c5307220d241818e93069a3b2c76688f71206231c77688b507f60b446124ecd9d9a23f4785cf0b0c713b3651f8c9111e23d1434d4d7b9af6314a749cf7703d535ee1c883490f8623e4490836f1eee23241a68ecb122a22dc1688e93192d323616b8db498a7314c1c88303104a205c40c8a3f1045314e7eb83910606314c0f58d7b11ee32344814d7b8a2e0e4418181eb18fa020c10581a71d9a35ec6f988fa9d9b37cc4774c538606314c48588c71d9a23da629cc5311f622fc76688ec98a7145c7ec84331eea314c45e4fd98a2e3dd44774ecd86de3b327ebc39106061f0c48688f9124224141b78ecd1afa2322766c2d7071a18ec33286290cda3b341998d59034e01cc0f3820a9fab14347b44f97847e3e5a7e9c52d0a293f4611b829a9f3b05347ce82989f9f079c6ac4fcd87fe156a7e5c64f0d313f2621b88fc9f8f10c428c8c549f8b14644404fc3896612646568f7a9e8b19c431c46438cb6190c31e852106da0ffc7a24fc1828e0fbc287851318ca11727dec51118c93eee29c82789f730fac28a4391861e0e42776c921097a244a71ac4bd11f914061998e3508a50e4628083911dc61e92728c2c51ca13b2e2428fb708fa3b2c6544eeb8042006c7dd4639886e12f424c4391872214047de8eeb1dda1ec40a3815d02be04b407243918a023ef47dc8eed03ce0c0c40f881b10221e9416b8d59028e057c33983ef019a18e41b583909f7f051c241850b07dd3ef600e81f69f733bac7dc80211f770b1c7014fb980463ebe0d18f1e9e7f010404345018aea3ee42b885009dc30d645fa45018a023b842bc87b68a033b843de85011dc2105479f83490f821f0c28b85430d32311c7dd87a9053e3dec66f84b3097a1ecc3dd8439090a3eba7ddc23f05360a541f5829d19be15743d984bd1f761eea79fcee10f7a3b843e08f3f1dc21ee43e187af0866314e16b844f18a632427ddc539076e03ec1ea4f0d9b6a3c32280c5710aea14027dccee10f6114062808ee10f793ede21c848508b514062808ee103ce0c0c3e187c109421eec7dac439090a11627d9c38702920fba280c5710aea14027d8c2d718d114061818f3f1dc2079c3d887c10f7a1f0c28b87af0f72) (q (ReplayFast.packedGroup 6 0x31e2702ce051fd1414e814814720a541860a38f571b15417e0a38fa0a0bb036403f815e829720940a58814a0b70b546784e5f86be397a82cc4370a4a12d482bc1c308c941562079053861e0fc27d0cfa11fd141460dc881a9c23051c708475382f21d4a826cfe905360074826504f8c8a197a826c02107120682825c35b065936e66dc864a9f7b056c0ae8f1f807e03920dcc1b9028e3c7c2a78fbca06f0d7c6f14d5f8a36357a0dcd037037141261148de2a07740ec20c504787023cda651c303194540262ba88f4985f138434290090d0506e661781b8a08b0e0428a5043896e3fca820c3031aad40fe1818338a07b04ec81a50098ce2311c8004c2f8a9e40244088c2f2079363e6c78c68a07b206440b88131b1a203a643c2d106b2321c678503b8cb61a3281bc56f1e3d1f5611487d4a05b12dc7bd5009a06e402422c4fd184b60a527e0c3051c593e8600c801d205935c609a8d708c9f193c3414f1f9e3e06e27bac4b70a46156a63cc2ab18f13c7e0a38fc11e3e144c7abc34b07e53c7e7ba829a9c5f0b446344e0d87ee37aa355c13b1f4117a611d82390d56033a0c7c18f0b0217a40f4458983ce3f420dcc1b9185e16247178e0d118e22d446c88f71e8e2462706c1b9185e16247178f57102e2044407836f05a23c7c67883050c7a38344414d8d86de0b441ac8f1f19e20c1431b8d651b193d5e61788129c5f22fc455887d1206233c71788ec9e8f0dbc7a34f1f85a20d6478f4f4785a20d641828f1f871a0cb4314863a9c5f0b44632c51d193633c22c4cf1f047e06e463288190b12231c49088b511ee246418282d106b238bc6b5832c8b13205c2c48649104a207c4088f27860a38ba632cc2f1172236c45288cd11aa233c18283fb06b23d5c7a38c651e4d40e6044815e9d4703ec7514c6582761214632503586de3142818c35d1ffd31968188c6508b5375e21c8dd6a03f0fdc7494e0b86de382a804c43f087a407a7a5c40d1bd506e60dc9009206e3d2c22c845f087e06c27a5d0370ae2124474481b1206a064c2b282f31e9540de03f8fa2a06b33f40d89033848a0a520dcc1b90af540c6288843f1fd140be0af8c5902b940b60729014a04f146448a41b983723ef4794807f1eea409c14d41b9985e06e41a58345067106e60a181eb067a0ce403f84f108b2117c28785110a1206e2814c345061e0ce2808d01b0529255e28b851d0a32255a701c021003610f47015009985e0f327c5c35d06be228a6b2c91b07f623ca617cc2f0ade3592781ccf507f23e2a6b2cc2f1aca0de476d840d1dd9359661785711e3e359440c88231042202c28e853f0d421a8c2c5865b10220d7478184e69edb10dc25a849a9b9b147428d88789acb30bc78f8dcd201235947b650099d02035c1de853306ee0ce42088343183d3db622e8dcd06ee30bc29990091b0606c2793c4191e4e0f826e6cdcd1ddb381c1cb4dcd985e3c7c287851320223bb422e8e8b1eda3192617d00d1b9a30ba7fdcff711f20fe44754ff787fe0fec46e4dcd9fee037c2a78ffb08b130be6178377072e3734814845908ba037c8168245036140b61bb85150a6e12426e6cc2f06ee0e5c06f83bd1f6a40a4701845908ba13a466c8245077a0ddc7ef82850a2a0ebc6e6902b9f522462814c3771e7b0e5c06f8ffa9b9b3e1c34d8671103a207c4128437097a373440e881f1e7a2092813c511048a380a812c8bd07f222ea7f5cf1b104930be617857a9ddb143c289845d18ca05547d14c2f87a6104c7f58fb501b60e5c1b5850f0a260dec22c845d18ca0bd4274813b204a246447b892111d23bb445a8c2f122540967c390250d353e1e6488f86a04b191c40f881118a2205a7f5c49d1fd5408e80d8296a043146c7ca501fa036008c0a18fe8a03b3b2c0a181011f2d406e12282470045406621f81a4a02f0d2460f5015830e056a7eec30520093e8e7d1833c9edb036c1bb8dd30ade143c22e8fdd19923db419e4f1f847e0a8c29a829503ee3c7c0d050138592008a7cbc23f054614d47cb827ca023144c2b38f750529403e11f8f6b054614d4252c295094a145278fc5130a1e0a8c78f82949fbb036c1cb850f08ba3f746e9834119920cfc7b6c1531ed940361bc814707e60d2c76d500b896e39fa804c245087e1452803c3051c7540161fc8f8b187933360248ccca0071e3c1de8a0a932f0d741ac8996a00310dc25e8dcd1bf53ffe25b84de95d330145fb832915d13ff628b83fb18d93fae19c833d09e2116422f850f0a223fac6324ffb8a1e10fc6b1c43d1ac60e5a7fcc13b18a13ef622c8fbd08bd3fde1cb854f1b3d356e6ad86869feb100473f4ff39bca32427f8c4b909bd3fb6200855a9fc331740d84d658a1e35921f1c13b07c53e9e1b98fa6995b14bc11f8295052e3af40a18cac9fbb0d347b54fd5819a3e860bb815a9e2f04ec765c23f05460a5a729c23f05460a526b2c3970a2210fc7f480bb06823fb40a6449d8af20c3424e8c298aea246224ec30d093a359447f88f306420b140f58c290ae2246a614c51707f61ef41cb80db1d961daa60fc0ff076d2a5e60f8c2905f22a5a24ec30d03d6207c24e87bd061a3f8440f4d6583d63b6c3de830d8aea0c32502c3fb140932b613e8ed904fe040219bc29f19bd0c362bc85711aca0cdc19082c7058a00841a6830d06920c0c47b89031242) (ReplayFast.packedGroup 6 0xa2c0699055826a0582826d00f04063e5c6fc84a7092a13541a38351092201e66038079057a2ffa80bc0c9017e057a7bfc515017a3796063815e975f10ec7cb900f094e2ebc0f78de508b101e66038bd315d6302c04e832706123af403c4de5835e12cc243846b00460b241c283811bc92ebe80782031f2e37e40d784a703de12cc21d81d1068e008c1a882a9035e0b2473d850b0a260dec1c28381029e41546f28f7f175e09fc13a4f7f81ca061c0ac4bafa02e2ebc836904d1ff63e2c6384de5913e22747bf8de4a0ab053c726815f02fe3772828cfb50af5413e82790511d6a22d446c88c7190e23da828c8b711f2232464388daa09f240c75a8904a09b23d448088b311ae23141fd8c86a02f241445b88c90fe6247c46d8f8b04520b445ec500f88763afa78ec38707dd37966f28f1c9eff08a43f187e51efe1fca7f4c8c506b222ca5d7c7e711fa22ac467887d117e2ebc480498186be265c4c04baf83860b441ad8bae9fab0a7c11d4f9788763dd60f88f5d895a3afe1a684b09297247411487f08ad315a428a4853896e31c20a5c0150af2052a2dac94b1b75052e40f85b51042052c4294de9855a312a6edc29f1895357629b847a99cb10cc71e4c7983ce31e2670c14707e531466f48c5080030bec0004c798606127a63ac43309311a9620086a498e7255c29f49f18af200524a5cdcb20c9214e4128f1b0d8f0ab482146a586e631ca1fec2d707f910162028dea8d2719847ae45b58b6a208a302c5210a46252a2dac577002913fe290840106e613fc2ad4407802a0c3c2038ee487fb0b544c3423986de0dcc4f8414b8ae6005208ac29f18f100568288819002a207a05bc34b202d005611c8115016e16d400a823f0296205c412880b053e3cb20a5c38b073210cc11f8237102e1b24363880b0296310428e81790d361a8c35286710d26196c302841b083a0fdc1fe83d9093212cc6aa829d0ae20ad4410822910a508e605b823f022a338400a8c75102d005611c8ce1022a02dc11f8813002a2092670c5b5016d321629b851518a7110c75f4641828e0a5a2e6c401047902de05b8818873f14840758eef19c20e7a1efc36f047b1a6c34c8647188e314c1ef414b902a204c1de8750816f207c0a58115016e08f41de875102f217347cb88250a2e0fec67145cd877a1d440bc880b18821a8c32d841b083a0fec412880f06be3dd211ec14b022a339428b83fb10261ab414e82970276357205bc14b022a3f5405b8ecb0276357c40a40b7849610cc1eb8ffb104a145c40a8c8506e631e466f813b0d621acc7f486930c82062c05b839f047a17346ed4fd58296045463a8fd4990b0a7414b813b1abd31d640a880b07f20dcc6208d5f0d321a8c09d863f0cb631d420d8c850ea13f560a583d7022a33944098015a0ce00527d0ce9908a13e5e1de8f968297052c82f881682973e8480788170aae051c14b829d102a204c6df8fd5029540760a38f4b1ed1403e6728fa1a01a205a7cbcf97203a0ddc1d6900e9e2b0c147b14e1f9e2a3bba672c23910491aae08482888b6b144c83042d98702376211dc3fb1c1633946444239a0a220643558f4b1026045411c8533102e207c1b7823b1f42202a11dc4330a3a310434d8693046e0a5c14a813b03ce387a11cc29d0546005640b881f0d921b1c405836f08661474620869b0d461a9433086370d26196c3028e4319e20e3c11c823b05ae0b3c16c8581002a18c42da80cf02f20ad420d841d07fa02ac1b1822719a53e867658e530276079c70f8f069eeb15c44104ebd8c0e167274cc6651d3135766ae8df09c3f191c33883df20ca37861fb84b30ad917ae10785ea90a702ac26e82150bd91aae40c8813022a37843558ecb0276151434d8647102a33d440b46ab9b9a378440b880b102a31041fc88530d361a8c06686470cb633d4355841a9bc3051c765880b102a31041b6869b0c6e0e346f082d71021045608a882290a7150c34d86371b820e3c1b788529c0b0b4c7244de9a09e37a24c1c2d705aa260a6f0c14720a932b670f868298f314841b9840109fe157a4e1c401138520b60a3831320ba406a2c4c1871f79045608a88188373337c157841a822b06e440d81150aea208208ac81f20d204541fd85890a5a10cc25b8e0506de20b463c86470ce2382c24d813b03ce378414d880b046e148c3494c798d0a1ac427082ad0ac120b625b843307f632b43a8880b02f208fc20d882d0caa04ec63c4e058776204a6f0c52d047e09fc64c8ebd0535045608a88169a4308a42704cad86de0e2c1fd85231eea1ac432386931c1608dc09d8fa098f3191c6f8482da02a0a6c70280cd03ce0dac6f090648b13162409d8575022a41a44108d21102e20542908cf50c9a1adc7778cdf0ab60a7425b8cad105928261fd83ff14111626828856f022a31e42c490689a430fec69045898b1208fc29783c9209916267fd85750b12207a836c5210a4621e22c4c433102e202c41088150a463bbc25b83730d6219c4349858920c91e1e1fd83ff0f0d41ae20b8be8a0cf0a7c4054c798ade31e483350698ade2092833d0670a923812833c115202a3fa4010801d072a0e22832c4330935418e7a484b5122904562b79053022a417e2058dea822b051c830850b0a260de41c38fe90536417c00c8ebd20723da413f808904f204540ae4c79847e)))) (q (q (ReplayFast.packedGroup 6 0x31dc0d6820308ae0f341ea8833050620d40aa829b053213a411b829d10ba2484494834f116a244c7a7891892531274772886d9206236446388f71252359464388b490bb15144ab8699188e17dc7cf884f111231fc48a484f98961ab41fb849d1dca359471a483599ee04e401183b11a7e0e9c24e82c8906708fc2c4cb4d0a7614541c080228ab715e451f8014800315e4000430f84ea049c13e41ab83a239ba000c1ab0002156c02081b1087e11642c4830f16891fe641d8c4b1045162602080888ab73ed40008a3f03562f7c22e843f0ab601fc01185890799156e41285090a1e31dc5f383ed07de0d241a68153068208b415481d10ab60f3471f8c0d07aa0a0c0848b75176e41a22c4c50f028a0fbc288850f07aa0eb406980ca83f720e41ff883483571fe40d58041000206c421f8459104a01040d88193032e007467f8c7709e20ce4181834906960d34154814f0b1207ec1e683991d460a0c419885d109d07ee0fd815a909f0424090884e8ff306ac0208001011107ee1e6810907323a8c141811b109e25e45db8b74835706ac22f845d00fe10fc5ef84f10a12143c19c8349069621b401141ab88be13cc2268fb500022f7c51f845d08be10fc68384e909e20aa42888da902ae054c81c8025064207ec63b8be706aa061c0e882f51d460a0c4a38a670ff20a7c0d58bee9b53022400b803f029e056a5f3c3f70ab52ede2ac8b6b17c62e745f28a7b015237920d5cbe7176e299c5c88497043606aa683c001104928fe21d845d1a0e1162419c839106e28fc4194d0799fe312627484ac97bf0004701492f853e24bc785892c97b30c7c6ca4b4589e20ce2493c517192231244934b05882e29dc1588c17151a0be460c4a7794ee2f6417c8bde8f233d34158906a8b1b3a3453040018af200043c8843f00fa163422b8205079a1e24284850f00463d041a2835309f11e261a1835109f11636000843b087e117c0fe820f89e6081a000c45d035a1e44000820e8817008c11cc387028a3d5c11c420f80fa0f3410783830045083e0118b4d18ee341a000c45d04062ee410281ad0f2201f40418fb500020d2417a834f1a8241ca000c001041e0f3211cc23907dd083e205820e84730514011420f8a1a144c7e44001846e36a4000858d041e08e476689f4841f28a43c48ffb06da237a000cda90a1a144c63b839920ea008c41e80c31e820a9c1418931164e0d1453d8bb717922fa405e80c7168a2c140b5810d041e000283ac50d0a2628a41fb8fc99e82008a3c8c579087a11741018bb901063ed43c882bf058241d23c8cfb5087a11741018bb90f220e1418c82c89c6b38d447f4a4d9ff62252501c8b7147223245018a471e8e29326f2c46316311e4604190728b1b36a43c885450b1a145c34c8ffb0a0e3f2447f458d945224146f2858ca0eb41cc1a783eca0e736a4839897d92fa28a44b7c96f1acb35941fd84bd11e141c68388894a0e7225449490719d6a0fec4494da99bca36a44bf506f81ae050c065815b02424052834cbd517de0ac45bc4baf8a722e3641e85149657256452689e714720c145954b898052016a3fac29f0fe9299e5d78a67171a2e22833c2791483031428a43a387462902807c3cd1d460f52683c28316a30f54069906902b604840654b4d8a763d0a596c3fb182129061d58c5c90db3d041e6486b90763ad241ec24116a120ee41d84bd107921961d983a70a2900065e48a7b17ca02ac0238000909f2d346838b2c8ab720942ad8a2910da12f4435455b9d6a213c2ad8a4110c933de07c8138977b13a46ca485d90ca0fec42e4bafa0ce2eba5dcd00f09592d46121802296632ee45d38b2d169a33dc5f5497996a22ef45d58bef19ee2cc22adc55b0a3e25e2520c6b70cb629022c6c8c912fe236c2c6906d09fa0e32836c5430d4622dc32d8fe493ab05e4749495392a627545954e9386b21072505c57907a927a61ff8a0a8f1327a43c44c0d879a0eb44f54a4188320d644454a2999223ad4351865b12de2f4420d49d5948227541828a2892e332443568699053e311c4978e93125925be4b7897097a30abc356497d92fa12f44bc4b75981a15645f4466f965a2e9c5e88a8317d619bc5ba506982a6030409c506783be0764535505f89de081a82eca8517a607745d4504f8a760e0c1218514924f249c2ad47f98fee0fec3fc504d96ee2a145978bed17a619bc5d4501789d2116203cc43b00f211623c8c8c71206236447b88b50f22321a7bfc14f02bd01e627480789253240c47b83fb209d249e7bd892907f6249a782c88f111a0b444454ead936a0b445014e6f8a7632626f2c8c911b60b4445b4da98a8a23e475688da996303ec13949f38a2609d24f5c3d51b520f323c8c8f7080223a23c6c76308021d823c4c9eb080227ca3c3c7870f1a10043c4478b8f220fe43c54baf97322e3453849479cde251a03cc079172710ec22e494795062fac5d38b4d17a22e4c0518b8d031a32c2498c29f126124e64a78945128e24e46438950817f02f405f85148c0b031c782454b8a2e181203ccbaf201e080c21d904d00f2090c29790170a2901e65d78079201e4134101843b0a960a040698de50192057a6f2c28101a6379428a407986a201e22a3c1d104f101e68078f97209a2ebc1018df9094e10ec24a834700f2405c2a38f7ea09b2ebc8078203209a) (q (ReplayFast.packedGroup 6 0xe8c5f58ae9053e25121d1cb7507462f2456f8b9d17de37fc04e82150d210e8e5bd829f07f625420f5c84f03d60a7c43d83fb10f9083e24e83f70ee60fdc49381eb9d6a1ab414f8f71097a2202095cefb025611ea03ccfb500f104ae26581fc80f301e450540f982c2057405d8ddc80f300040fd807903d620ec4e681ad1452000479a80798af20f3400081fb01f2102c1068209032a07f421d8079202e27d203cc1fb0002102c104843b01f215e410681951c120e8c41880790692116409584f10696201c10789e7148e26d442e8ee0900f27ac28981aa841f0a9c141820f1066201c5f583fb1069128625089e9144d102e1d181fb13a606bc0d681ff194e0ecc4fb857909e61164288843d079a2154737840b10d6280a4fbc1ad035e27da435c283054e083c5f643a3874607ac0fd800110d606b45178a290746000479a4a2f8002273621d8f2a90d707ec000883a83d700040fd8f9703d60cf21d1cfa5000207ec07c83a3107606b40d784590a22142421e8ca710aa32641538bed08162734435485590aa0a0a1d1c1fb000203e441d81ad09e60e8c514c1fd04110e8e0fd800101f213cc1048e0909d236541d189f5863a36521d1c34902560e8c1548cb08747151434d83a3054e0d2c782883282570a0c29d80fb05520d2c73a40f98af20f340fd89f5035e06b40958459087a03e4011412b83f63e5c0f589f5025600040d781ad13ee082422b8e0912720aac4be82ef87020bbc16449f789e6116428889f6825707ec0d681af1f2e0004141823f025627dc1048e0905223a8a4fbc4f31d9211640a18d7e93eb07ec00089df841a274e279845e939b0a7c43841eb869607aa4bec0230286408a4a7c381059103e6288850f0286034c07c80ca927308fc737486b87463c1a42ac2a91d4520ee105845d087e10ec0fe48398a7641122d5c0d30b5520c603c8d948b7b16f45308afd14b507ee2bc81fb1049209e1bd839683f73ed40fd455b899612b20fdc82303f620c400a855b06f20e5c06d83d301be035c43583f71af23bac011843f139a209c41d4831904610ec0008f2b03f60004648869b0c8e1a7421d845908ba20e427484ad19fa037c41848398876117422c84e9095a365467e830301be3f641cb815f0a260ddc09d88171ec636c442a48318d46196c0b08177106220bc7498838925f14dc7a141fb83f6208a419cbe317ee15645fd41fb904a3ed449c801503f60fdc51441fb83f625f40fd8939000224ba0fdc9390002253c0fd89d3067a24e400a883293a73bac19083651dbd209e14f88268ab7156c41c41fb80023ca40fd49cd907a25ca0fdc1fb104925861a283f083f7258449c80151066121451483f71a8200540fd8a2892c324e400a8833090a0004412892fa05e00541a5834906060fac41d89eb125d20ee41d8c4a82570574095815e927334bc5de8303099a0c74412843b095a000422e8939032a010c0fa815f052604ec2a2869b0c8e1a744b08f63102d253e4a78999802a20324becd41079925e60a28f1c92e70dfc722494f887613cc22c4807933228bc40389f5139a253c16881c3175924e667e8938906720cc44a49718a2211624b7c0c101fd25b600e8b1692d719146c44961919e355c476495f864210f422e4947815e03c249cc43b099a12b242ecead13cd20d64fb89d305a2267a419c88f1126222c6c6888c8ab720ec41b83fb1d690e8e31b896b12da258434a896880030e8c419800109d215e42ad8f9700fa3ed441a8cff035a30fc1cb815505360a6411b823f053a217449080db051631dc4938edb093a23dc4818b2d1231249e1a7902a8b1b040413c43a38af200047da8c77106a010467f83a30a2614440cb839708b206c40aa815701b6035c27884e901060ecc1458023124e228449c839701b60f4c1cc858d057e251c4af83a9182230145fb8c09064a277a4afc97307f605e4801494792fa2de249cca2912de41c2493c3ef07ee0d3c3b98a290b191dce48288c91242409c836458d8ee625cc4af81790b1920d622e87918a1e3cf21d1ccff07460ece21d8bb887470e8c0d6804100020ecc22c866f8a1e358a1d9c001074620d410281ad00823ed422b83b3054e391c49c43b389d2010463b893906ee0ef4723839705163b4c0ab84f10a2a0eac1d783b30cde249c3c88fa91469249e493888b120a2c142c6492796ea249c2ac8d6514f6351c455493987a624a606d886d987e0e5a41ac379072e05543fcc3f306960fba1d1ccff008200040d8801d087e116427483a3029e12b4000804103623ed421f8835104a0a743fc4835904601040d883a3032633fc41288351c8e25c44938d65103120d620983d30212036c6b8815b0242293459843a386f20e5c0aa80db07de0e8c1e94791948e26d43c8858c906715e422c883308760052107cb7b053e25441fd8938800300042ad88330af23ed41078153079a0f5462d883508ba144421f81ab1ed120d6000855b1066083c2bc8c5b09d2054c0bb8f9701063ed4101829b0532144c14e8835124231dc4368ce1069240aa41ac835109e22da41ac5450d46196c42789051d262322419c07d08b2117c288843d087e080c7f3829a841f00042ad807d0af23ed463b883308ba143c288843d087e083c704883516a2008a41ac3d50a220a0c80782911ae120ce000855b1f2e01f404185791f6a) (ReplayFast.packedGroup 6 0x3d0e0908cd49e830ac45554f1d814a02a478e4f3d9de22a7a79ac2f71a51358e6b18aa89e5706840fe4f2986922ac2053c0a701463c7654f8ef1149d130e2618aaa9e1b11bc0e84ead9d5a0742785c00d154a0bb4782c4611c113bd60ff822e9dd7092c0e74ee18f16293a76fc10901de059409a8a9e81eb0aec184400f82e20124126800b19a6335c2ed800f0395002e004800b01e93b3654d826d155529060618a409d6f042408780ff15353a361cc839b1d1904760b9816f02d22a6c54e8a9f023a084c5274ead88da2ada748c06f0432334a701c02d1559379e5548261153532e606081251a091e2e70180668c5b084402680ab06a60d3455a8ab100e23bc454f8169082e18743168e751bce0d82109ce75009a2a9c05581df005601742c8860d1972084c5518211031a37fc0e28ab904960d4c1a68ab515622ccc4fb817302de0e6454d8dd31539084e73a8aa70156077c015805d0b3217cc2c8860d1bca11841158ab906a60d3455a8ab100e227dc1cc839b153604843c58b1504da2a74555816d042508ae55381df0156085426e822a9d1b041c54d4e879ba22a9273bc0a500b939d617b8aac8cf33854551867919a237942308ca69c8b09845544de59bca345a261c25b155108c6146855703fe3b24118849509ae136c2618ab89c7f01bc7484e359ba22a72711c1d903ba37b45504e159bfe37b2701c137155137fe055821f03ba0bec0e345ed8422012c2f64ded9992293a6f2c2b915591abe3578127155137766ee8a9f023e09526eec163153a049c4b7456b8ad62ae24bfc46305720bb2495c29f125524b614f892c875f0ebc1d28514926324c44bf4955988225526d8ce8714f936a66f38b0e962336a45888329156536a619583251561084e1098a269b1b043c0794cf9813233e26c2c32506c535fe1458da49acb2e545d481db15091cfe6b2873e9ae3069c2814d6582f21e7a548c2fb1521358e09b80689abb0ddc77b4d5b86ba10725b5c50d0a2211e2593cb6b021e2c9a23fc50d08fd352e010801f049134fe69f81ed202134fe01181492045346e0f880870415344621f81ad08b9341e73d8341106933de16b8e4099970ff446c4cc59c723ada078c0af02e603c2660cd1b13ed1e562cf8ea6800f0294003478b81fe00740eb47878f0e1e2c3ca4cb18a7209f264cc4931ab9321e22084ac836b07c40f981b48a4b149482b4c7f97522cbc1268bec98f7110426984ac98b7088c42a4c119b6a3612133c5150906327c1334c0d83da0a6a133c267039d30261ad84e697370c5c7724b8f85a23c325c5c35306963522536c53109a611ea534cb8b14da29a25c5cb8b03ba076c5c74b8b9716077c5cd4c0587f639fa044c51b07f231b201cc03901112fbe6f68e4297d70dcc70a4be79f720a6a2adc4410ab52f7e25c851f18e12ef62658d4893e7142c4f945af82ce02a42d743a18a0a0e825dccd5b09cd2dee0158b7a84c707540e88263193d2ede00e80e0816702cc0784bad834207d25bdc1df00b12de610e861c96eb0af41744b51804e016a5a6c0c5020d1f3e037806d15891d0e3e781790e852d163b2876107fe1dc2598cc77165b0da41a0833c965710e4243845a962f066c0e74b1581820402582c00d002606ea57ec4b91e1e1a26114868895ef0c5c1f94ae98172040a2f8c0a30be201724d6c36d135a0e3a3fcc50f0ff119ae335855e95070d6c16984df1c46113a53fc4b7072231d419284de949b0c7c1f6485588661994336885508a128fe7af8498946b10346a04a2f88c62ffa514c1550299289e0238d10940700a405880a103f705040fd805a93ef0af417341f98162058c0a041a383f207d40d184aa93eb05cc665467d9d4e352c33e49e9887612b24f3c4411ae5274e2908c7b19bd27360a38faa936b05ec6624957860612aa4a9c36d073925461fd83de928f069c6e1492986fe10341db492797420e6c5d348818a22142413c486b94d6118c53f485d847e35b242ad065034e079c103484f88621ac435986b50cc2198c2c58f5490773a7422e48079ae607c47e1410b8216201a41ac083067920ce04d8ef490630124660480782ca251a003c2fd005a016a001c10f000e0bec62f86750022000c57b477387f63222337c4ad18ae120a2e3c0fd04f111d61ed8e76881710f422c41fb8b8e164a0f5c4750a2901e680d840a800307ec000807903d61dcc41d81ad035e19bc7954773867a3e5c348c34b093907ae7da81ea841f0de41be814e83d715e400081fb00f2083c0f5883b035a06bc3b98c3f072e035c06d8023087a116427984f109d2082470482a907a61a7c13983b1075a1a423b9c1fb000207ac41d81ad00f206bc61f839701ae036c34f802304920f4c21e84590a2a13c427483af07560a9c14186919142222c3488c091a8e2a0a348cb751802351c2ac8a7a841f0a2c06d9055051507ae2bc807903f607ac107823f0746117c22c81af087a102e61f906f00450e8e21f81ad08b5083e0f581fb08be11640d781ad087a0aac4be41eb80f207ec2bc800109e6082410681ed035e115c49481eb047e391c1e941eb800207ec03c84f304120aac10681af1f2e38240f6892900ce0a2c22b84e909e215e44be8c3f07a6083c1648ce1075e0d3c1d88d390526057458a817703d6254c59589570a821a8c45b88c90cb63a4a0f5c83303d6))) (q (q (ReplayFast.packedGroup 6 0x31454d8093015a20c4084804919a6176c668800f154606ec55781c90396004c0c682e91542015c0da41d7801e2a8c0058ab503762abc0628a9b0092024c0568463024e334c4188cd10bb604240e58013031a0d141748aa115660bec0daccd9149d049e0058ab500e207da045c067149d003e1188a9d0192007c00b801d039e074410f8bae801b3c741a28ab2801700740058aa31dd6002c551800f018a2a6c0b981bb155e0e6c1188a9d0192031c04980ad003a27d42e086170116335c0378071001a2a9455882ed0522118477d81d7095209bc28a408b803a049a007c00b15460074007808b024f095423081d081172aac04581bb155e02b40628a9b001e27d42e0861700162a8c0b9839b04622a740638093003a335c00682ed08c20a940eb8ab904ee369429a85590e49022e0dd8aaf015a031454d800f13ea170430b85bb00162a8c0b9839b0092024c0458cd71d223c2a045c231153a0324131846104a9003e00581eb1545002e0628a9b001609340078aaa801706ec55781271572118c0628a9b02e60e6c04980ad04aa002c66b400f801e2a7c0dd8aaf04622a740628a9b012602b400b824b155237441558aa50ade01bc04580a11dc1022e0b9839b0d5616a2007c1bb155e049c55c8463018a2a6c0b9839b04622a7404981b500de022c0058aa5001e092c6e88aaa836b099455384671e3a06d4559446783762abc1328aa7018a2a6c0b9839b012602b42d481090bf1049e1528265154e049c0628a9b02e606ec557839b012602b466b824b049a13445554265818a2a6c0b981bb155e0e6c04980ad002e029c1328a4f1de22a7c23b8ab908ce32f42d44467803a01bc0388aa51562119c253c4a703f911de05380c5153605cc0dd8aaf0736024c2318e2304b9119e1188a9d05223d02132c0a7018a2a6c0b981bb155e0e6c04981dd04ba118c55c8ab704ca0a96038834d156109960628a9b012605cc55481bb155e0e6c05685a919ae04241258ce884bb2d5458282ec84ab06ec55780c5153602b478e8ab3068a0d0455a8d4f156108c655b82311e3a029c5598cc3154d08c60628a9b00da05ac0568093009232d20ddc0c5153606ec0b9834f156906ee0628a9b04ba11dc551824d15560994527825508c2092c0248093003e005c2ef8aa706862acc15582a51e3a155c298901b0376076c55b8aa108ce11ac28a8ab901922a7403685ad0bea132424a8ec88377031454d825d049a2aac049825508c2092c2ef8aa7054a0d0c5598f1d0556012471f8aa51ba22a7403681bb0b5a06342fa82311541177e1a88093014e09542308265149e077471f8aa5018a2a6c12e824d1556092c2ef85ed00da38d22efcab909ba130e1a18ab288ef09542378ab684cb005c3c5425584ba092c0628a9b012602b400b834f06920d0c55a8ab1156605cc0388f1d155209942d4810900c20954527810f153d099600f839905e909761a78ab5018a2a6c0b9834315663c74056809306922ac40388cd7073220c40848aa9156e15541e881c586fa0e5a002c05d000a07120f5c01d1dd5050673a81c7149d03160628aab0182030c0f5814115520a6c65941f786962ac20f5cf1d1566358c52780a11e862a7a0daccc3156d05060628aab02822aa412e8ddc828307ac551804b01822a740368093002e025c2d68cd30b9632bc2fa8cd102822ae40da834906960d045578ab308c607dc0098e5b1c462a9c13284950bbe1312132c01d03fa127411941f79a2e293c0928060836b030454e806d012607ac551804b012e172c0a08ab919a6334405680171562395455a834f068a2abc55984631a2a293c35780f700c1050605681b4818b030454e80ad018a05042e581b586a60d340fb8ab48283031409380c1153a05b40f58aa3009601b40498096824f3c741a38ab2818b030454e816d053a07ac55180c3012602b400e8ab9018a3c745598343068a0d045578ab51562118c2ac83db024e19ec31084c90d0212542388aa4824f3c745598345156a0d0455883db0b960502062cab901822a740b681eb1546012c03680930986334c66880c507320ec4557897f155903160608a9d00da024c0b681eb1546012c2d685f5003e031455a812708c60bd455741278ab2024c264849508ed03161a78aaf155203140938104818b07ac55184630096030454e806d012605b42d68caf053a03140618017003a092c1328e4f0396072428a8aa5031a388c72e8aa1154e10ec0da8df8898707ac551804b018211dc24a846115722a740b6806d012616b42fa84c90ab22e2c55a447781822a740b6829d03d62a8c02580c3003a11c455281911de601b404985e70b4d11c614b81fc83d739140f5440388e611dc28a421f88d22ada0f5c01d039d024e049801d03d6073a0fbce55156107ae04981eb1572088426141eb81260074756409588e207aa049caa3043a2aac04982a9043e2ae41a68ab106a62ad47a78ab3042e2a9410e8aab015a0a4454e83db1caa173c31183071559024e10f8ab9069a2ac41a88aaf057a0d4c55a8f4f1566085c5528211154e0874555809501260244056801d0aae135c0fb81fd03fe0a445508a9d031a0f6c72a85c90b9e160431a802b0806293c20b8f3c9e9f087c1d7c3471571067e0ba8ddd04ba2aaa0cecf4f033a067c1d74f4f80420bd27a6c4971549134611984d10555) (ReplayFast.packedGroup 6 0xfec47288f30f7a37ac44d460187ee246c28b84c584ba13141cc8413116218d448b8c2904ba23fc48d8c450d46190c46a87bd06f2180231ac8b104ba23fc31a86791942246233cc8b104ba23fc1af834511621dac3f6806900ae2a042aa8a988c6b22c431a891704ba131447f891b06be328448c86790d6e190c1e488d48cf3245c48d825d11fe337c7b8827f0fda0d141148233179d18d612e84c50732104c2ba87bd1162097447f8919188a1a8c48d83990c86235430ac3791dd91806830889a898b18542ba89190c6a1dac30a84db098a23922d7c29d1b3608fc44d44c584ba23fc48d86e10dc6324475a86ad0d46088414e8f710cb6226c20d8419047e16bc7518601052a3c1426246358c2a15d412e88ff02f2338c48c462d9c120a5230ac615120e18b448c891704ba3dbc47f44e384ba23fc24387ed1162243c114835f1eb212e4271462d922e246c7b0890f1eb21adc32d825d11fe324c458461591ca245c30a88d51162097447f8ca107762462310c1cd0349185612e88ff122e397c45846138972213c7ac45f584ee17ce7b982968bdb0d2419c425d8af2245c2d685790bda230c2bb8919122e097445845ed8af2245c3f682290aee24642b9891b0a2e1504350858b09ce0d5c3de8e7b103d17ae07c820c8bcf1574271cc6f09c5177e2c585ad09cd173682487ec8b5b08a43f64251916622bc43982510fbd16665938a7a8b0b12dc3498e408aff32b426f457d88723bda2b5c09304f1158e5ad8b1f021e29aa2b0c1a71f8d137621784fb1c3212b2268cd030365132669d84b0898f15846378e288987037c809447782ca05f2053c1111405021621d80a7172638dc02082030109119e23681d4875f2af459a42eb915a0b9645182d711490b1e25b9064854b057401f815a84df010c020815e810f00fc04342659a720bd2131c981132e272a130c4a1148d09761ad8de284ab29c45e782fd17950936097869e846307c4105422b86ba137a10fc2c70641084e5de855b069215f20fbc541045233ba0f5c4cb13cd07a616b844e83b715cc28b88f883af110c178847883970d6c70741c9803e006c07041c787f228720e0ca0707fe288a0dfca25141228da0ddc50b0a2609da0dac4410876122a0cfc3051b920f820cec5710001066e1b985cc831b12dc5604141860620d2093cc87040e12cc714411d800215ea076c1f10961031612f85630555029e18b84b081171444284827480bf042407185bc805702ec514400f9d7e1362005c3111a9100160028aaf00160d3c0158ab48017003c5598005155e049c0058aa30422358c52781dd014e2ab401682fd144e01c4794400f800a0d0c55740059ac6293c04580051566049c0058aa30422358c52781dd014e071c1d7400585c2049c0058aa31ac6293c0ee80048017003c55983411562017c0058aae80bf003c261400b801e2acc00583451569002e0078ab3024e002c1a38ab900be03b40b48173153e2a6c09080fe80bf085415e8071014e358c52780470016334c66880c5199e017c17640c5842a029c6b18a4f008e2ccc2c8800b08c2329c5508b7b0212335454f80c51d6d00ae0c68aa8801f2adc0938d63149e003c557802b08c211b455c821509ba04740a081df15422aa433c8cbb195209842638aab153615640b88ab50b0a07da0a0cd63149e380c0a0411d9ac6293c2c8860d1bc900ae0078aaf024e088c6b18a4f194e2a8401581df028216642f9822b023a07420c6c19f02e62a6a093c127154d062e58b8ca90415050617d8e76824f34cc55b4093993e074202fcde71d19014617b86a8800b2abc55180051542049c55c8dff1ac6293a002c211009a3c740058e1515720d341a98ab1156a01c415e8e7500a216b430e8cd3195e164466882e71d1a092c0028dec80a3002c0b48173153e2a6c7788051149e27dc30a8617195e166c02f80050212024a093c21104460d345588353156a39d40388f1d0c5a293c0158213144e05a454f411d84462ae41a98ab50316013478e819303362a8455285eb023a03b60b981751d9903160878de68127092c07f408b85f22ab2028c00b0732004e0908100801f11bc0ce81d0801b05a4599400b80162ad4028800b156a003400981bb155e031454d8093015a005c1a28ab3001e2a7c0b28003149e0d2c0308ab1021201c42d4400f81da002c55a808b154e0d145598013001e2a8c04981bb155e118c7788e75149e0d2c116823305d6076c55884db0c2a2a842fa81ff1e9a1312076c00b156a0d1455981bb155e003c5518463001a004c0628a9b012609740b28a9f1de20502045c1bb155e003c551846300162ad40068013018a2a6c0498e2304ba059454f8ef1068a293c6ff8ab28027002c55a800d03762abc0628a9b001e2a8c0058ab5015a004c0b280ed153e3bc42118353149e0d2c55c8ab108c60af41a28ab31a2e184c62f81871dbe2aa2009c127018a2a6c0078aa30116092c0098aab03762abc0058ab504622a7402480930b4e179c0c681b5037e37440f48aa4836b003c5518231153a024c71f8e86831b092c231856a8117002c55a81d700a30d4c55c401383762abc0628a9b001e2a8c0248093015a09340eb8ab9054a334c2d388310b2a176c084801305c60b940288ec5000a06d455040518212003c55180c5153601240568017038215fc028808a8027)) (q (ReplayFast.packedGroup 6 0x2eba091c275024609f2558c135024209e2135c51304d60eda557c53d07a515861038561041111ce2878473076d2ab607e80e095570c0c6bc45f38be609f2553c23f154e0a5a554c23f1d960a8c553cb1504f924ee346858c926f21cc34c8c47126a3bbc45483fb115521161c08c8490530fec76d8844854b0a9476d44e5926620a4272888a926b1a6462381471dde0fdc6c585131ed113964598c910d32311c7bd84b3053e147474a8dbb101e22bc4f384e492671ffc45b4829926e1ffc445893b0a2e20a44998de91d6124ce25984b9096e24cc4f38934932319541fd840113212a96041815c93a703ac4e94aa389663262550c4b7149d2a7e06683e29537342c6a447ff8ae21ffc3d645318a62134c2b6432795362a7c193832515c12a7e5f9832b15c92a6e5738c0306522fd23ffc56f101e22cc3ff888b153615cc06d83bd153e020c6d6815f027622d445588a71abe22a254fc8b50ae61514350858b153d103e0a3840e953f22ac7c58a9d8566139a54dc80f153622ca271c4e31cf52a6e2b988b50eb622ac0bc85450d46196c6ad8d0711452a5641e82789523020c7bf49a58466081a3ffc571114a15bc3ff49a3828e3b2a4cec447208d1ffe3d688b50ae61ffc54c888b1e9622ac4548f89101d1ffe2b983690ffe2a4454a49859a7635ca3ffc9a5134626743ff89848cf30fe433c4a998ae60f322b2c5651ae51ffe1ae90490ffd0fd61a483f4952b261c4d883fd133e0d742498c209523293445143e3810620d40af830307c519be220866e94db020c1054a4f8b16316c2704a4d991a3c1a4c6caf71b260c5c148898c939b07c47e180ec854b0de41524425939a3382152c14719c20c7c21282a5204529262898ce0931b0d4c25743fd931a0ff44d24a478cc629340114a419a76145251cc4d313cd28de7718d8b03da198a517c0b9020128ae520810094530ae416d4a27864a0f72512c519096a3ac2511c0830419287625a84de9427134c79c4a0d9cfa143c6c94a0783e2366414c8511047e1a9c6b94a0386f2310a4b3c51505262eb2207c40f1d8125764ae8a991d5e30aa4aecc1d15222a524adc96712b60d744ae496786b20d7c4b349fb9c123b62327d0590c9e138224cc49909bd27d621f819308b5275e750813c92b33fec4ac88ec9397049466c499b80d601c4565499780da33324caca49145627ec81a89d68fdb146c3f649938a2a198e1c3838500450ebe55e83af157e0cac59d45259da21172251c4a3132e110429285710f7d128e3d587a51eea128c3d287ab03e2144463e44a38f561e940f8823f052a0a743e184a31ae6264c259899489471eac3d281f1088214943df84a3099a12ba2b0c041036d128e22085250f7e128c2ba87bb0f8214943df87a50f5607c425789e91ae61ee428882950cc61ea4729856103e20c4418e8d1b002e3e72331c24b1d5514963dd87a50f5607c44cb8511087636643dc85250f82198c25984af1f8e069c188831d1f26346a331c7c10f4a1eac28c8eb11f8e088c6b845258f561e940f887bb132e144414a829d085e1e6c114899b09c21a1c3418663188e14946fd87a91ca61f0a4cdc4b90ade1f0a4cbc7ab1eea1e924cacc4b0f81264e07681f11f5e14bc11f8be7188636624c7c5350a29260622481ef095925fe0f8820892ef3cd46a98d3c92b3241420088de929b283451d492b87f60fe44c94499864a126248ccc971ac23db248bc49d1af1243e0b481731639241e6098a2f1751016601480a10222016247fc1f113d123ce2188e3c91cb0c5c6a448d58a3e0fec2af48c386ba139a073c01f0036039a065c0fd019522c66128b81082e308a44dc5110ad5086610e8219172d213e4958976903f14342898f2a873b0dcc200839c8fdb147428b894c8a4f152c29389588f9f1ab41578ce28f17128451c40dd81aa037401140a782c6029a3b5c1651b191b862908fcc8473007411c40f5864a03d2117c201045d075e29b81d68d5f080c64546ab888229b2354c09916a11a960a88f988d2f01ac3e7468d8486419a33dc2bf1af508e600b82388cb3148435246578482284a186c495061919564c7899b07fe265231ac043191d02ce0b580b28bdf02742f780748c03142c6a845df9ce22ff22e6c0df01ae314a2d7c2d7182113167f286550cae198434e8f791c79097627289170ae2131448c825d11fe246c3008635123616bc12e88ff0836131463589188b5f22c42e688d50b5e241c2628f091231173627289170ae2131448c825d11fe05e43b583bd11ca246c1ff8bd08b5f1ef42728917098a0672159c2b31e411396262891909ca17322d6cf3b0a89139612e8f5311fd138e111835709cd13162628575122d13162b7889b0f7a097447f891b09ca2354458835f0b5a23cc0a384e311861fe41688d8f11ca37ac1bf83f7098a3ebc33d44e384ba23fc1af87bd103e020c271815d120e05dc66245ad84ba23fc1fd8e5f09c6241a272c25d11fe3d4c48d85ad04ba23fc27284188b5b226c3de825d11fe0fdc1fd8edb11e513962ef865889c715bc48d8575122e097447f835f1ec2243c26c84b90a3e154c27288e507fe13142718c3489cb15d448b856f123612e42d785ad09c916be48d825d11fe1a0c3468c470cb637ec20e8f7102f216bc3b5469387fe1a5a340c3f719c519ee29188828cf3339c622463587fe) (ReplayFast.packedGroup 6 0x198406d8a6d1b5e13946668ce5191623147ca88bc83bf15e43098579020a170c28e85410d32311c2b8844f03be2382227c57101b614742a08699188e1a6c33886610a7a32b41c8844f166636bc666836b12b20cdc6c38c6d05ee22da2e1c51d0a821a6462387b70f660cdc29fc5710f85113e2b8851d11be15021f1c3c702090b8629e83cc849f29b40a541139a0e184a082c25d020a1d5c08981051015044e08981050f51044e0898105049e15cc3ed88851112094e1149042849f1f6c43e888520920d7c43941138a7a067408281130fb6093c4428229208615cc444424f8a8a1a8c32d887d10fe22140bc84331f42356c0d3844e82270414089887f0a8a1a6c33884331f4221dc0d38c8d1925044e08285450d46196c2bc857110fa22240bc85171b6e21c443d8681122d041608981050e81044e08287a5022617c4082824f155e14f414481890a3a14fc35086690a7a1e6c82c825308723c4c0338efd14c2015c3d64253831212443a18b76849f044c3df8105820a093c5fa825320920b842b9877085c31d941af875a84a72fd428e853f0d42162c3a785730e9a2a741af874a849f0414089876c820b170c082824f17ea15cc412424f820a2fd42e185730fe641241ab88b706b639ec4644105822620842e181050be2044c2b9851d0a7e1a6431f85f7188e1a6c3238637179e235c48f84391dde376c1fb84b3049e239c459825311ea101444e425386de327467880cd05a20f8c462424f853e03ac32c8253113a093c47a82e1037a3efa07cc08301f2288a452c8cf06be229249bc233144504162e18105022610d62b98cba820b044c2e18937020a41241ab8bf50ae622dc1ad8e7b0869041649b85c30a7a0a242f881130a3a14fc34c8c47104215cc5e784391e2622cc03380570772239c0828e68926f24dc2e1c51d0a7e1a8c32d8ab90c26170c82483571cf63e2c455835b117d170e30987e702f2341c2e14ab98226147429f86a30cb6184c48081791a0e3fa420e442188423b6a502c5730f8517c62f88a0502262abe2b98c64940b044c2f88a05141715cc62d47e18a7e1a6c33888210fc2235a502ca050a3a14fc34d8671195a31aa502c51d0a7e044c2f8869b0cc213946728434926f044c3f78bf50ae61fca42ac1fd041517c608985f10a7a0a240c48efd09262dda2f8c1130a7a0a2442a84e5092617c402b8069150917c62f888558a3a14fc34d86710e92184c3b687670eca32b4824835d0eb91f862d78cad118917c628e853f0d46196c34d86710c261f9c3f787e902f232b42e1cd5b0fc1044e2f881130af21e940c4853d0512215466c8efd16ee29842428ed30b862d6a42ac53d07aa062429e82890f363bf45bb8fb71076344434f84f303a6299a2f8c53d033a044a2e1c4db09e22db42798b73005a2da417e81dd1409044e08987b90226147429f8699188e170c2b88579121a23ec7778ab9112d170e089851d0a7e1a6462388e10ae215e40efc90d066e23ea089c53d05122abc08981df0a7a282a0efc51d0a7e1a6c3308e171c8200dc35084db07721e940c48efd16ee3a04278869f09e62dcc5308b6910aa0bf410a81df0be1044e6358113155e14f414485790a3a14fc34d8671195a326449b85c316e132663af85af0eb92dc646785af117d170e28e853f0d3619843388cad1c821a8c32d817919c610741fb85c2926f223c2d7888c8b8737ac24e85c3117a36dc2b888c88b870c940c38b7082272abc28e853f0d361984338837707720e5c63580cd195a15c464c8ccd02261d74672875a82271a8c2e181790226222c49b88b6999b22ac67288be99331f8467287de926b326446548df8d32311c46f889111d63bbc49a8ff6955f15e455744e389c6288a662cc97096a246435081e70b1638a4103484b86be212a65ec35b066932ee4108bf510492f3e5e78f7b123d28761af8a1c996b1a7c659c2f9150932be4688c79114932b66f984331953069c5364c998ce237cc2198c8d034e22ec536814b1121324e53688749917238467288ba8c2726643d244738a1211ca135c50d04d5149e28d8526873b14841ce451f8a3e184a001c0a1000508e600f8238933701b44cd44c3872a130a63cc4331c2e33945f781a714da22e2637c14b111531ae0a5880c94db29b463c8834889f22146358874886b15cc61442cb859610d42274c6b9f0a288a632c7bf17ea1f0a62dc90d10fe2fd44844c2b97f22ffc17b8c0a9853231443a8bf5119113f65f784fd1c3930960408fa29847324455086a087430a7c5f6425381d60e841294c219cca36ac0bb807d08360fdc51b4c1f9182386c4774c1d8a3a23446328c6d1c1a23ba608c015112d2fd625b8dda97cf12f46ed4bd18e76359c39c4bcf9df209725d6ca030535281610885f0929b28144a64b8b808605624bdc193040d0fc624e83f0925b24b44bd4a0f8a3a3f120e0c1c107f6283a5c0c37f12f2307a5bdd00b1b2e0fdc55547a7802a1e9a5aac131072d2d4628b855c926f24dc3d64b3b8082010c0b04b358046360441c4b33878e3bb2593c23f20012c1611f819a95ef1424288850f145e15aa573c43b209d2af62888509157a09e2565c40b1d3e116421f80dc957b27d40e84ab987ee0fec6f588ee8c5b08fc3168ea2837706ec0494ab786ee0eda4a6c94d1441068e0d184ae956b0de428a4ab3987e))))) (q (q (q (ReplayFast.packedGroup 6 0xff643c83fc91db0d245c048df85ae3142441c4d709551dd668d803f04611d2e3a587748cc7198c44144c980460c7c264417b89be0d5c0bd48a587ba30ec1b789ec8fa305e43e8463b9a762ad20e5c1cb0c751666214859891130a7c49148718cc60fba250ca6110e22db21c0c3811fa50b262858509059100e601c813302c107060e084a091070c7c164487990f227f416882d513b121e616982d5137d0fd61d483f48ef730dc3bd487185f22dba422c52b1eed20ee05b82c8905b11b4256482799e628b23f0c31509611f6e1a584ae867b055c19e478b950a2ddc0878b2e8383070451883f9143512860e08a3c84c31284130878b07f2287a3e7c12f00c11df6247843486db13641b68c128ef314dc62984828eef1ddc3be83fb0ef102de05b801f06411d3e3e7874f05f20bf460c47cf982e2a2417d8c148f671104497884500451ea617e82fb17ad1e4e5888da916191e0e2208d5c8f0310e457b477b9362261c1ae899e8cdf132c33747758ef61dd41ae87788e9f2a2c17b8a8c8e971d2c3c9835b0f011d361a483511b291af658b846713d1179e25b85e6881f1af4535436d881e0db23a5c35906be1e0a369cc0b17f20cac57546bd97420bec5d2400f801e12b2340c34908d63652334ca8f1d722a4a32ac5f71a4a003a2fbcd3b095917a65e68bcb05f229c223ec34708f9177e4c886551256268229fca7305ee29d2207c9ab081d0dc61af8370892f30d45e38497186110d66058a8505fa2fe21c6c5df071a3a0c54041c7950a302c17d8bfe837f071c0df440f935226ca1c9c35913c506fe5088a45080206fa0e3ca09038e06fa1c6cd471ce50dc681d84e686db269c4d742eb9eb62992167cd81107a391a131cfcb0a8105ee338903f18e9044e6ec8c53175d04160bd8883020a098c089410582f61ea4089810502fe0bac167817b1b9a202c2a08dc50d36033431b836c85d70b3c089817b0ae61fb42a0869b0c6e0bac439436d90f2370443b42eb90f221d47178876859f04141e3811382f60b3c08987a8859f05ec43e87a902f61514351865b0d36191c31b861305d60dc408281090a7a0db4438887510ee3084167887a86db033443888771b82320443c836d10f50bae1b8817b0f5205ec082853d077a0674175437182f61ea40bd837110fe21dc526887486e305ec08283bd06e20bae175887910fa21d44428871081e0d74044887a86e304141de817b0ae20bae3f6887910fa22241ff87ce8567051c3fc417b82f60972131c3c10209077e41d8d11035e21b20bdc2630c2605ec1c6851d0a821a6462383710a3a17a20bdc17b020a077c1de838d05d610d41e0851d113a2254159835f11150bae28e85410d361a646238637072605fc2b98dc5019a0bac29f902d190223e229fcc8111e90e4e28e85410d36191c31b83930a7e23b42e1c36f153e320229fc51d0a7e3e24159835f115114fe4808f8911e90e4e2fb88d6871b14f41c6819d0725141e63b8a6a87273ed43dd8be70a7d0e361c9810503be05ec1c683bd0f620e3428e87b917de1eb21c6c51d071a225c2bc83bd086a234447d8f8911dd0e362a0838d0d35113e2198ca91c2d10d61bf8ce1105a40721c9c5790c250e363388cac86e31efc8168a0485d7235c81688da82f705ec131c1050782077a0bdc61304c63104351865b0d3618dc31381df020a04243db87af0f5a0d64749817b077a1ec41688393066a0e34017807506e2347a167c36f190233c481a830507ba00d4058816f13ae033a131c51d059e098c45f88c51f160aca131c2cf086a0bac620869b0c6e077c28e853d089e0db41318cf105a222ac2e188b284c723b413182b311e90b3e16782ea886b0bac08281df077a147429e819d0a0d0bae08281df077a19a421a82eb118110d628e85af112e10d447d4669877a310434d86710cc214746574435915a0b441ac8c1c86db3d2c08e418f9ace31d46ac821b031d077e1b681df0af22aba0efc36d0af210d41b68f8303be0db42bc851d0a821a6c31b8573185219a45fa88eb116e38bc46d466991ce17c446b45f7919e229415945f19c5e22ca283c8cf1172170c46b436d85c2077e08283c703be1474082836d0a0e17a63db87bf05660d7c3d645078226147428387bf0f6e1ebc2e1c35d0565141e28e80db104e14f4309844f0a0e10e47898079035a07b44d245079dda143c7c0444f913a22544ad82b286db170c0ef82cf8a7a06720efc1df020a0db43dc8109059d0f8e0f3891886db0f8c1b6857914150f8e0ef82eb8a3a150434d86710cc20bac0a58c6f17de223a175c391195a31e4175436d83be0414084836d0f720b3e28e85410d3619c421983911be6359c01b851d0a821a6c31b86990f621af416787b286db0f8c0ef88e111a223ec28e85410d3618dc6e080cd06da1a8c32d86471822225c6108d7d183d0f8e0ef851d0a821a6c33886370d3204140848433072237cc6b38037034e24d41f18c6b0fc229b45b882b306ba22e436982cf86da0b3c6e085e90a0d0f8e0ef851d0a821a6c0828109126a37cc0d38391006e19c46b384330d32311c31b8c6b14da2dc419b83e306da16bc1678dc10a0e1b4c2f443e38ae2236a0efc3e30c26077c082844f11f6242428e84e506be0aca227c44f0f7e1edc3cd904906be1392159c2b31771113e28e8df3034e150434d84330ce2) (q (ReplayFast.packedGroup 6 0x22d217dc8891191084e0d781ad00450846087800683b301340388cd2820708440ec8e96808b0ec408140398072041429c82131b5e00e408282130af226641b384cf008a2f3c4364045899e00e410982fb0af2266403e816102660112267c039034e132e7d08483886609721cac48309e63bec2b043678072041417d857904262664292839710da144c10781cd1562056a17dc2130a7a15e47334213872a00e408284cf0a7a084c06f80d70cae008c0eb8bf48427037c01c810501b6133c29e83950516035c32b80230b9a1a7c55e84f104263c344a642138a7a120c1788bf48073156c10981f308820d9c29c823f0a2a30fc0f88ab50ae215e47ef8bbd09960d2423c84f11fde104c29e83d30072203c4ac82fa84270d9c29c844109962ef4422801b058a0afc72882130906188412c806709e225361c6888a908b253429c84cb06f22114337494d9b0628c2422c44113021494559436789962ef42ad853d162e0a0c4a68a1901be036c0338c1503e606841a4888b108a0d9c1c64c1581be035c265855b162e25342208bbd00460afc7998bf58af23bb250cc4cb0ab62c5c1cb894d8a1623b2413c827129a28625f7cd990a2203b22b4c98d087623fc0f88f130fc2404480d8d9914e6310c2b44b5d9c12003a0d1c317010a2a7441a81a296130c94345436385ee0d8a571c607060d2b860378e2090a300b402d800701422d72413c94d104d1d5611487548ffb08a442847f58fea1ff2529cae314a60be45704a5b9612296c17c8b0697cf061c0b0484b90960d641ad88629097212c42647538ea6217a5ebc3950b79226e284889a979f07b42224bc98466083254bc35f13790bee17d8a96934f14ec41e89a7004519a60d78f8e85f719a417d82fd183517b62878f13187d171e29d85c687db17b429f40cb8486032a160c34f06920bd416083ec97370d241a18338972310ec007433b86ca0cea5c0c3791fb23f825b8c3ff16d310646de8f589667190c35b482d8882315c4164a95807a049454a4b11891e01946b24a77828e0a6c53b8d228283050451f458d85a6255a139cca70b1906ee29781bb04e5171e12185c6961b39441904a4385aa22e24d8cd8300f11dee181900487271dec521839313612bde11f82a31ad9057e0af8014957b08fc089466f977a0d243374a9f9e920972548cebf0bed288e0f78a4681970e0c06545ef83da40ca292c07d0a4905ee25b817a862b144c2c4407f81a640e203dc105094601ec03f8083062a25fc277857109a329cc2888d72862b128c03f808300f6136c29e844d0ae20a9c26884f109ee288c7158cc9162e0a0c18a905d15d62fb45d48bd3004a08742f744d1894639ec03f431581061344511407f80f60d9403f415f9fde057c540407f8946041403d8571101a0aac18a8a8100fe38ca18ac4cd1a59057e18a833880f7128c55e80831c62128c29e844d00f6057c49b85a515260f541e983770af6360c2998c8e82bf14f4226807b050a124c11a8a9e80f7128c191853d089a04241418abd01062a441c580db077a057c6e98493165e2bac5858df5015e346403d4a918a7a041454883170af628d41e64a918a7a151455e810515ee2a4451c857a95231a842c581050946113444e84e3046616947158a9103de03640db4af78a7a151434d84a3157a020c1418109020a0c8c226848d15d62bdc5428cf91c72223c0f889871d092bde09781331b892af622682350a7a0a0c2498a9f97a61f4c1148820953b2a7c2878a9c948f25e452341a38622068c55cc311068e0ce2557ca930c692a7e18b8ce0953b39f41a98b9a952700847924a8d89ae201a540ca8112f92a2e0f884d7062212ba544c7a5096612e44f387ba950307cc8084a0d87ee283253bc3031f9d29d625989e6931b0c5c07689cd0a1e2632539c1f118f9128e2518104947b28f408e87b8947b28f43d74a45810e215251ec4a30f7a1eb474c8ce493131ffc4c44a3188822eba516c2c71efa40c24cbc8db149a2322310c3bd132d111622286208a4f0e6429347e1888e1f82261c0d70985286e21c8abc932f0f24599416b82d6265a349c5210d251dd668d8775002e36bc7ba8511029a3662509c51d1291126625b8498942323cc196461f89722b02196cfe506b20b4c67283fb07fe0cb430f82fe94170b5c22a4a09863a12724fec379175d1206237826a823b120408e49ed8ae6184a4d4c23f101904764f685710239269e07e856a823b14f44d4811d134d27b629e8f8e935314f42bc8f8e92af2b0482584b312ad269e3d589ed141226a44d387bd13fa1eea1f1c3e31ca526a64f6853d135235ba504c57113d928166d780dd07a527ee29a82a313f6394a4fece5303ce24643df49ed934e2e4c2a2869b0d3219c462387bd0f861eac59387ba93c712ac2b6c34b0ad9226e287889a8a4b005c06f8f7e817f02fc29246218482188201cc12f00712766022802293af10ec3408a12936707cc03c49af86b63e2c45549ab916e0d6c46449a98ae212424d3cb93020926865c88b9d03b22f224cfce09134926467048fd092bb25743ff478f9b02264a0d2c515034a30fa3c2c78f060a1e124c3c34906a212ba476c441153514c663d8dd10a6110362998a35081a23b24adc305147d24d658b8c8692571cfc5bb47a98d02124a29fca770f5214fa27cc36509f121e65ff8cb517f1) (ReplayFast.packedGroup 6 0x334c1a68bab133212ec10a8b9706c62e641918dfc85cf0adc0228027173e00ac53580070b2216dc75482df86962e9a022c011160202b40578044856f2e7c01382b70b22001c535802b826600aa15bc399173e18342db8f3517420ea40788ba6805700ac072cef101c909361a48ba0844f0bdc10ccea90736170430b8d288183030400941839982016a067cba500222c040178027173e34c469e8a6b0b4233442d980cf00222c0405780b1163e2d040928d0d162a30dc5d040f180222c040138399076203c458f40e594d6009c5cf8d3101c9055e58f812d02a30d0c1a28926825b004458080af005e009c08585b90b62033a08bc10b163d03a61cc839b01722c5458f40e3815e3aa205cc39b185102d658f8063824a01a2016c0071a122c22008c0b5174a09345358b9f00c6004420a8027005a001c684868a80c7004420a802700c62b5401f815702aa2d6c5a08163173e02d45d280a902fa174c2ca80070f9e29aa031c063173d02d62138010810f2eac10a8b9880c7021c04c809b00c629aa043c011010e2c7c1268033082a009c5358d31174a10a45ad81650ba1021e0088415004e02e408d8d05174e045c5358d31174a10a45ad816902fa174c2ca82b70d5100b6191832b010e2b52008c0e9004e2e7c1268a6b00222d6c09683cf073200b45d280070b2218342db8f3517420ec458f80b3168205440c1402d805a03a40088b5b025a0f3c1cc8b9f049a29ac1a18ba1016a16443068d28816b009c10c402d849a0b9a008c02d049a004407480e30786046c58f80b506862e8471388a7073608461a28ba6816b00b45cf8ba5067a1eb2016c24d14d600445cf8027005a2e9405a8d3115a902d619e803f02aa2d042ba806d02c622cc3e780a9004e29ac02380070b2218741138233173100b6008824d14d6028405a8b41005a16443038575068a0da41a08ba706862e8c5d0832308e900b65cf824d14d600b401382e700b502d65cf824d14d600b4013815515aa02d403b85a10b2a0b9c35440b586520d045d14011973e03a401383cd07aa31641cc812f02362d6c5358b1f014200b4008805b0b2216dc3b580b304962d0405a81550cfe2b5205ac4a30f8d00460088b9f067a2ea42788ba480232e7c07483d5025e29ac0168c5916b6028408d8b1f079a0e64066802705ce016c2c885930b6e160c3b58675002202d4108844d1cda0b7c191838f06d218f45d286a318820e4a173cb9f067a389c13dc343174908462498ba881d303a45d282e7064608441de827a85cf03a45d28b9f067a0e2c01383a7025e0b9a1d3c0e9174a2e7c19e838b004e1a7c173ca6b005a001c2c9858314520b6c5d082bb05cd0cf617e824d14d509ee5cf802706562b546938a6b05fa1d6a108cb9f01d22e941c5802704222e84126834914d62e8c17e802d000e0c9415d833c84232e7c0748ba507160bdc15c827b01b6046c096812f010e2c7c5ad8a6b15aa00b4108832b067b2bfc2c9427b804e0f4c2ba874a81d3009c074834106860da41a28ba1174e35e41268e2704f6229c2ef839b0ade2c7c08d83d284f70ef42b8877684331aa42168ad481d30c8c074812d043103a619180e904332d6c1c5824d14d62e7c10c82698686389a10cc0a1005a009c02d85930b0628a409fc343174103a61a0833d0305018e0318b5a804f009c5ad8109030e009c2158b5a80bb15d4459404580262c7a013c02714d60424034402b9a4e2b52013c1770212013c0888563160202e401383b10201009e015804f02ee30845d0804502222c042b180b90142042460f81010a760e641d38865004e2b5401f8c851b023c7c1dd8b9f1c4e00b469486170b3601745578b10804f2d045d08ba70142009c05c810107320adc5cf8d29157a183c0748ba28057013c0bb8c21174e044458085630142042458a802b027e2b52015c1550056350c043413f962a0e645d08027027e2e8c15b8b9f13ee0ca4616413f962a0e6415b8b9f1a52183c074c59f1a7a03961a08ba4808b013c0bb8c21174e158c050810901ca2b540138045049609a411f8241173e0adc13d8ba101d22d046558b151a820d041cc8977174903a60138ba702d2028455e8ba3173a009c5d38047027e129c10c80e8894f01ac2538bab00ea08842ec42e786922e8a15bcb9f004e013c713827b87620d2458a8ba3157a2d02022c0e515aa013c0bb81111602158c05c80a102122ba402283991742389c09fcb9f004e34a4307859f00e90396027817718422e9c0b481111602028402380e481d301b42ff806d027e172c04b40e5807e144428685630172042460f8a2b04d208fc120827b07320ec45ce80e901c2039415b8ba11682130c0368e2705ce33447488cd3172e08842538baa986f0e6479a4c2196b630845354c35974a2e8417b8b9e98632d0465c8b1e9853049458f4c218212158c08883ad145e2c0260fcb5b14d6158c08885dd160127d64fa81ce828310cc041833f06ae050260ec147140d306e54e8014983306b40d7878e94470834103807d144509ee41e827a982f12240ce4c158aea06723edc3530fb513260a484c897eb148425b8fec976f24c403d884e957b0aec1948ddf1d7a01da50cc019176d26660378d2a908b0c0c2598d9504b9195e6c0845c87c712cc625428587c6041212bc257050917360d78d3e899f07c47ce4367871a))) (q (q (ReplayFast.packedGroup 6 0x5e433c841b11ea0fdc1bc80f481cb033c46280e505a622ca072c0db00ce240462286a30cb61a8430d869b0c4e198428d80cf118a3924068891111660cb47f28e93123e0fdc44e882102ee2bdc298815a81a30e4412e406781a223d407280f10ae6247c033829d01d2042c76083f71d6a2a7c44e82a50f7d03a61bc80e91bad042e2b9891f19221a64623869b0ce2039408e80d111ea244408584b31d6a0fdc44e8edb0f7d042e0858d951af2407c12e410b9fb20c0c1f4863902160972033c573123e034447a80e5023a3f6462586ad09660fdc6bc8067153e042e18f810b13d1019e06888f506f2039408e80f10ae6247c62586ad07ee35e476081171fb210e429c8dd713fa0f1c1dc82bf00ce22cc3b68b15189a1d3c12c8598822f12cc08b8349153e10e429c8266822f27a414882a881e303c406888f501ca04747ec8885020a376c14f843b09661ab42568bd907ee042e0ca80231f662272072c0d111ea0de407288850946310434c8c470ae6247c77783f701eb362c44e40e59212151434d866101c903c62b9891e81cb034447a80cf118a03942178431122214e455a80e9847e2272072ce3d116503462b9891f19220f1c3b680d10772239a068c6990c7e196444e8b051109022628d808919463b5a067c7bf1a0e2082060ce7b104102ee2b8876c817300fc05d815501c102d62ba876e8167070c00340a7853a0a7c05340b18ede312c6ed829d014f1d5c42e8758811b2d4424d829d0eb2079c6e340878ae21dc202dc2290e91016628c826308c9011e03e8208808b2a1c0ee8bd4805b21ac543402b896a08a432740279042009c11487d2804f08d40138815005a00ac40c402d8782124c1458bd28057208c4108de306be203a013c8231042146c5dc82350926203c5e9828b026e29e417e8bdc80232ebc72b400d984e2bec1948c32800f00b45d3802b173e00345358011004e03c462f8597000e09ea016c02b07520042015cb9f001a29ac008802b1746009c1a1834f174a2e9c17e8007005a229c2c883f915c500360068ef116b50046008800d16b63d0c0234011986a00345ad80cf15aa2e940238011014a0162008c02b174601145d089f70c2e166c0068b5b019e2b5402380111602009c5c4805999ba29aa022c399001a2d6c023802b17460044580802700b229ac0148121008a03045a0805b084610a45d38ba5081e05bc1ed80a503f5016e006818716b501661cc800d16b63474023c00d16b63bc40234051852207f2023c011160229ac58f80af1742009c5cf8e2704322e9c15b802b1746009c00380a50b22166c58c86070c1203d46c284b5060d00365cf800d019e2b540728ba5082e00ac5d18027005a141a006cb9f00562e8c0088b01001a2b541948ea70b3e021c09f400d801a0164072816900562e8c0088b0106862e840b181d900a216ec0238e2680a301640088b01173e00d4072816900562e8c013816303b233442ca805b13ee0144535408780b200ac5d180e502d201c402681630b4d0036006802b17462e7c15d80e500222c040138b4107b607e42e485cf0b76188c6ef832905a22b540538a6b1d8e2c7c0a880b2801b00445808b9f006a03940158ba3004e00345a080b107b6021c068400d884e01640158ba3173e0aec0088b01006a03940b48071001a0da41918343174201340b18cd30b4e16ec305859f05b63a9c7138ad5008f3b1c0748116801b01640088b01173e00d40158ba301ca05a40388027001a023456a80b5017229ac0238cd30b2a09a402d40b9811a093205ac0a10a0d023602c8b9f00562e8c072816900e20044580809b065202e4108400d81ca05dc0158011001a02346d783970a1e0ddc0b08ec70ae213b42ba860109560414130400d94d609a4006408d973e00ac5d1802706ca31dc56a832902ae04943bf40879d4207e202cc059010e29ac09f805180a20392043c04f04d22e7c09f8027011a2c641a38bab09762ea404388b280b302340088b01173e00d40158ba3004e016453583431742389c0c14059816a0044580810b00b229ac096824c80b3317c2cb8011160201645d4822519862e62043c4f509d6021a006c02b174603940b480111602009c02380290142016c2c885970c1a181c00685d502fa0d1c1a18bab17420af44fb8b7507f212fc18542118f2a169a072cba7069e03941088c34849b31dc56a40e581ca2e9a0b1c09b0142141c56a40e5868a00ac5d1834f17420af40728b9f05ce0934317859305be0ba4026817700e2009c5d288510152361453583250b4e058c0b28c30864b12ec183c35317550b9e5cf802b174600445808027082a107c5d280a9064a00b41b08a6b0c5e18cc2cf85d51d4e2b54693812508ee2c7a16fc0e500562e8c1a78ba1057a183c6688631049a105420f8ba501520c941b0424d80222c0401a802b1746093415bc345174909362c18611064a0c1c16e83d7089a1ffc20940e5869e2e840158ba300222c041cc83ad13ee039458f40b9804e012402386b9163e0494535402b80562d6c0138341174a02a41a580b881cb318408540b9974e05a420b817d049a009c5cf85d30b2a001c5358cd1174e3cd4028c0b900d100ae1a08ba5049a009c5cf802b14d6001c2cd86090b2218342ca80a5008e0adc0728ad500a20b9c58f80130182005c5a0806d067a05bc16f433d973e) (ReplayFast.packedGroup 6 0x289c73542df88ce27d216dc04b15c10a3e28d8ed6818f031c14742d9848616aa163c34b141100be125807a805300a401740bd817a3b4215ec0cf1239002e26a800a856f142c4f142a58042198a142c7a9092109ee4eb86aa84b309644c84267874a0fd2126c9d30a0a0e7a112c58b0c52199471e82d3085e255a0b7c16f11f609ec12e824d1202099c112416f82de23f4126890104f609743f38229050a24148218903090e099c45f89af06d208cc5f042858ade09344808267117e240c2a287e70d4208a42c589af09cd09ee40c816f11fa11047ba889484e740b47bd826994ea0972131c6370c8e170a126c81902de23f412681eb1129093612e88ab0aea240c12688cf09fa098a126c575049a098e47d857100021eda126c575120605bc47e80390f6d05be230824d120a05bc4818f870d32311c131887d1ef612cc44a881909a20412131c46102de09344818f870d3619c4482826304ba09a462584b3112a206411f81f111fe35cc6cc88fb0a1e14247e381a704161edc0a1807d1481098e21b84bd0936312c0f38f45112905be126890508c215d448082631d2a3c3c43e889504d208fc12e90010ce21a14156816e84c71ad42c585751202093448288191156187c13188be84d3206414e885d1129093612685711201093644a88ab1032093447d8273117e09ec12e856f04d109ee545881884e710c41ad82d311e62a0c3338661096612d4315868504ba139c0f88223095e25fc1818073065d0936126856f120509a6142890284cf2064131cd070f6d093628c88190fce08a45128eb104ba12cc47f4225917e089425b89050ade10cc45f890311563a6471e422588662a0c4554219807e277a108cd4b133907ee3aa8746801b2c4c57d8b87167e003433e41f985161e020c1ca710aaa29e20bec4b91fe505be83184e081cf07241e380e6806b0a2c2a3402f805e00d452a40b597062dfc17c8a64814f23dc05388e88163135c4c240a78306231a043c4dd18a9016e0b780870eda15c402d408780b605f4043408d9c12394a02dc1f900b60eec046405b80b602c43b6875b06be029a02dc7710ec202c43b6805b0ece15dc7b0876516e21da202dc749011a02c43b68771016a097402d87690a3e0f145a240b581621db43b887610a42023425b843310a628fc1fb8aab0f19016e02d80b10eda1dc43b085210aee1d945a28c71096623946a4877b0ec5016e3ad808d0ee215dc02d408d8eb61d240fd8771016a1d94058876d0eb208a43a0808d06e107ee2bb81f982de1dbc058817d0ed905be0b78740817715545b740b181621d9c3a08575000102d605a875f0ec21d943ad86430d4615d4648876e816b1d842908557168a1d943b680b50ece1d6c1af8ca116d21dbc7b08768816b1db42ab8b450ebe1d9472f875a811b0fdc1fd8deb0ec5016e3b2875d00b61dbc2ab835901621db41dd8b45011a0ab41b840b180b602d2053c5770ec902363498760810f15bc3b7405b8a7a016c04680bb0ee1016e3a8805b0eda021c29e80a680b702c43b8805b0ea22bdc3ac405b8a7a041403d805b0eb902c629e80b080b7016c3b880b18ea2029e053875880b71dbc05887690ae614643b2835d00b62ee2058c76f01621d8c3ac87410ea2051c7658c1d020902c62b9876506ba1dbc0fc80b10eb2279c3a841f98966134c12e843312b502ee2b7876f016315cc783825d0ce2184c3a086611c2e069c720843314da1d74169875a811b1dbc058876904ba10cc08285171922034434d86990ce2311c04684b70eda1d6c16a875f00721d02058c25d08661dbc0828c970d361a643388c4701621dc425e808c81630974219851918aa069c3a88cc50175029e3b780a703f21d7405881fb0ed102c60f88c87096602c20fdc76f1c0a1d6a0fcc98d18961ab43b18c9109660fec34c89e70eca311c3b485791e1e1db20ecc1b3147905f60be875a83072fac12e417d8a8a1a842c5875d06b6016c273416f9a0e1d420b4c4890001058e445888f111a38bc448415b8a16144c1be827282af1e143cb4151847e17ca0a0c53b028104862bc812118361e920a0c2751d460a2a09fc1050f8104868148120825b0834103808103da008a090c98d093a0d9419c4117828e12dc1638c7503ce0c0c085ca49053503d625b814081e3279c12e40e989aa279a072cb33066d033e44e8085819e021412e8f9710410216410806701ca12542a2869b0c8e041411f8901010a23d446b87bf12a2341c48f88c5207a3b2a072c08511ea033c4108573123e1254082823f1922066c4738699188e1a6c3389001122210e449782d904260472042c7bf113a0214480806711ae033c08e8147080a319c137887111ce0fdc204891f135a1ab4066829d1b5633fc14c4085810a019c46b88c50a8a1a6c31b80e50be2239a072c89d0f7e38342a286a30cb602144628fe51165021607280cf113a2a7404240e5913a1efc6838406819f033c03388d71212151434d86470c6e14f452688c5004e1efc2e180831c6e23d2067c06711ae24242a2869b0ce2198452688c504ba10cc70b81a70f7e29b441040678f7e20840678909023a019c29e81ad035e17b4072889d047e01e42bd843d131d03960678909020a3e5c44e40cf819e2314033890101ca239c1de876d0a8a1a8c32d89d5116503960338901188a1a8c32d80e50eda)) (q (ReplayFast.packedGroup 6 0x115419a82ff1d26026c01880751aa60bb20d5cd5f035630f20cbc51b19363ec20abc07b020a128c0b78157032e223445d8c1d117a357c14781ab82760c0c5f741979b9a150434c8c47020a2934465888f10ee0cdc46d8a390ae2065a0d0ce4905ae236c4678c970d32311c08284a310ee0a7c3b98813119a3074447416d80f604142518c910d361a643518647188e196c0d089410dd61bb40d5893f07f630147058ffd1b6e235478884c102da26d20d5cc1d124506866488699188e128c03d8105053e1dcc45e8c1d111906665118b3b148d065e082853d141e0af41ae8a4d1772234c1118fc7034e140c44741579026293440840e189be378420c40d780060254030c377072e03840cb8a07077a03841bb8d8301ae065c0ab83bb033a00a40d58061000604140d08917068a06620d0c105116a0a240d081b5068613c443c41b585121df20d5caa519aa39ea0abc3b90776055a0d0c53718a60bc441d419984ce0a241b34197818e000c15383b9077a0ddc6c180610776031c00182890af6067444581971262213c5db8039125a31cc218869b0cc238f417d419797c629ec17e8be909e22fb2070c3bb01c1062e082889e81c30ee40708157818e15ea070ce8102aa035c06f83bd018e000c070818b0d3e15d40ce84ef09e6065c0828d3b0bee07bc0ab84aa832f0a043f88d6503fe06dc0cb8c7d054e24c45f64157804607c4089c31f029d03867408155041a037c06b8113004615d41de80e11525031e2b9815703320ef40d080c717ce080474e8f5c818f06ac0cc83bd02ae000c06382110a660ddc06f80d70172008c31a8ec2835706640ab8003018e08441bb8d830356035c019802283570ef42b99014834306641de857302ae000c063821106ee06846c180330046035c80a41a182ae06641de8003018e08441bb839701be035c05c8113004506663d580c782ae2a2c0ab81f1018e366414c85110ac9031e0ab8033000606640638a8c833306640a181570ae214cc1bb8a4100fa3f5c5e4419982ae07c42b7857300060ddc3ba83bd051215c41b481991e6e3e5c0da898718561ffa0ccc37718c60e5a0abc56f016f000c08280030f820ef420683bd0ae6061c3e085710ae602dc1b48083165902de3e08571077a15cc00183771cf60e4c29980b705122dcc0ab81791205044e680820c816702e4104409589461f02045c28312260c9c40080b3128900ce2248032807f06dc0cc803383de3d72014c02320363032001c53b00060ddc62e80d50625000e1de80031d01004629d80fd0196014413e400381aa0eec014809506ee022c0018019003600fc42a8fdf0896004420181a08023000c06a803f041a00ec06f83b901160eec29d8ab7068a0cfc0198e8903ad000e04580d5077600a404a853b06ee01841dc8e47022606ac64f80230896035c23980031afe159c2bd40038a760ddc0148e47012a035464f844b080611a401183b907760e641458189002213dc00141ab8052391c04583bb03430a2c44041138052391c04581131d662202089c0291c8e110c01081d0811706ac0e383b901fa0eec01480950a760ddc06f83b11c8e044c10c820b041a06840e8828b067a0144045421980c202e4145821905360a5c100826d14d221e43ef421990f2222a0ebc95d0af5071e0d580df01fa03541dd802906ee044c24741ab87762ab46128a3d0f8103561de80d506ee0e5c29d802906ee15f42b580fd1c8e10fc0d5843d0776038433489a681c3067407080430431055e51a8157180500a61dd8511005211647898243038e124416782f1065e0d2c1a681d6838f00a42888459047e04ae2b8808182d21eaa014c3bb00520ee41218241047e144404a853b06ee0ef41cb8069155e020414581c704d604ac43c81d11aca1f7a040c029057e0bbc1de824104860ddc1cb80df004601a411f83b105e2123c145878b0eb100a61218241047e02540408028857f0ddc15f824106273f5c0db42bf847e02541208377148a0e5a040c081077a3a0401180e1057e20d2014c3bd05de090c120823f0a2202540408e81004603844a78aa5062600a2095c12b20be11e2135c48f09d20e520e3c3690926071c3ff826b06c102061bb8081072e010c42a426b88fe2dac1a9826a86c3122c1b641d78482090c01182f103ae12043bc42ef87720ef40c340d587760a2a04ac0950482090c06a82ef0636008a19ec201030e0572177c0d5012a0904121851105de008a06ace81012a08fc06f87aa806728f4279818906c20a2c5bb4029848608fc0a74005806600a4002409587760ef404a83b91d150256723878301aa0ef41dc83bb088e10ec2248023008600ec01f80df04160624247809481ab03543c183bb006902561458e091aca24aa008c3bb002e007c1de83b90312169412183770a7600d4145833d0b8e369c04a801108d20d8c51e836116ed0d8e27c84110af500d607e8243003a14ec01a43618fa21d12001cc0b150a2cbc5bb800317fd0cf61c182430806171a197c43d129d0cb615187aa8653341c3d5432582c21eaa191c5ef002908be2a58527143d07765478bb103ba2f6a025c04b16f102960f6822f13b1026604c80a5013e294204cca6301322b4a185c79d06b21e7a085c14702150c1e70b825c8303054c0c042e98452230a0dcc3ff03710b9e1b9840117be3d6435886610c8e) (ReplayFast.packedGroup 6 0x5bc35f86d120a63e2a004c0df020a002407b86dd1bae0474047c37b04261b22004c0df020a15c407d853d19620734004857306f23764502400981be041429a827700120d342b6400980e201bc0048bbf026a08cc5b282b117690026084855701be04141258009011e0244038806b037e2bb455f82a10bfa03ba0dfc0df00da33fc2b9811d0e621ca46af871e836b037c0828513047e18843d540fb81be041407d80e90d360ef406f81050a6a05541798928833f01c40358db282ab191c08ac06d00e204520a9c55d1e1e12cc64386de829f07c45c841158dae355c36d411381be01c40378f6681d3151406fc6bf0dce15dc06f40c98a2a0a5c72880c90711037e36486d11a0e03a4038806b01be0454089827f15c9044e074806b00e204540378adb03da07c44cd805115da054c08983f70aea15bc2098155068a0eec1128af3033e0d7414f86f282270454038806b01d22bd40378adb03da07c44cd80510ade2bb406f85750786054c0df8113036a0a7c377411581be04240a980e9001201b40358349022a07c41a58341043e0c8424e801f058a3ebc33d8107029e2b245678ac7159a089c55d414f82a615bc0a7411581be054c0748697022a071c087856f06960c8424e867b029f099c0a78224838f15bc155411580d601bc13f8ad8821f0d3440340df81d22f9c08a80e9133615d4038806b02a61a940378adb0522050c0f681f1052615bc087897d01be08cc2f5410f80d601c400d810f18a60b0c36f84d915e2074456b410f80e201ac4cd86a515a20e040808413157e2bd43c3810f0d3e295a08ac15301d2061c2b7834b038e087c19082c50cf63ebc0ae81530aea099c08a8224838f08c47cb8043007d054e074806d00d601bc36881471b56266c0ae8ac503da08e40c380d90632008a074c56f01d105166cc8247016103a62ba80e9010605140a98113038e2254038806b03ae1894108411380da01c439b872f0e22044c6b483bb0c4a3c8c38d41c781d205140a9807d010605bc0da8d9903e214441238a90836b01c40e387091c761c320a9c06d00e21cd439e872d0dfe36241fd864b0c9a19b435b8eef0de608fc72c829b1b320a741018bd111aa2cac36f414581d2020c0a281ef036a1c3c39e88b306b2054c14e829f0de6396437f415383de01f4036807116ae2d4c0a982a8836b01f404181b5010608641ae86f4843301b45a5855116b107be1a08960836b307451b82390ff20fdc01483851f5e1ba4038806f036a1c343768523053e3c620dacd69036a189479786f0828b03a403e8145112a054e1a58a36828b0fcc1c3838500522252074c56f0aea03a40a98147112a05140f781470106090a0f7c07d1a7612ac25881ef06a6291a0a9c5750ade020c038806b02a622540eb86250dfe084619886f483af1be4322806d00e23624374415381d215d42b7807d0106050c076815307ee104c1dd8155044a067c0e3873b0e5a1c5c7a38218838f01b4038806b066206d4312896b0e55067e036807100d61cf4397871b066235ac6f8415580da1c2c39987350e6e067c39340ed9a7603b20a9c0e90aea15bc036807100de054c39987350e6e1c9c6cb84b70cee13fc326871d1aae0eec4674153810601b4038806b044a053c1dd81530e7a1cbc38d83311ad6355a0a9c1530e5606d43964153828601f4036807100de36241fd864b178a18a433682031ad2195c5e8414f8226054c372411380da01c4035873d0e5e1c941988d6b19e903a62ba856f01060d2c0748267044a044c10f8321003e0b140a78faf0cf60456374811502a701c40358331036a18943228720822b01b439686f3022a1c8a089c225028e0902074c0e9069601f408983eb148e152462e41138ade03a410183b302aa01f404181530dd20d2c0e381130df5071e65583490a5a3aec1db41138066080c2ba81130dbe13546434113834e21b408986f482a701f40a1834d1309044e038806b0862140416b87170e260b9c38a40e98ade15d40e3811300fa050c0f880e900661952089c1c702a6007c0894153838e15d44d2815300fa07bc2548023189e18120e3c56f069615d40aa808304ce0894120822500e201ac0a3832112be084433d81c70c4a35a419988d705ae1ce20e3c6450ca2071c0eb872084cf01c403787330e6a1cdc6cb866d0d6a40b444a86ef028e14bc11f8b0c84870894120c6ff0dfa06d4374422580e21c3c388870d1c761c240a386f484331c0c38387010e0a06d44594211872e36bc1bd832083af359c39441c780da01c46ab8c3d0e2506d6038806b00de368c19841a18a7a128c0828031034206d4251803100f6071c41588470a3a0b4c2a08e490d4221842c5803910c6212c27382290fad071e0da80311016113428e81c7098a1ffc70f8848838f0fdc2518105038e075c44588291091075e2a0869b0d421a8c33086270c36196c5088824838f11343ff85710a8a1a841128820836b01ec40884a30062041429e81a181ae055c776416d83e2273435384ae82af143c1be837906f600cc7ba8525004500c603d8031119e260c2d6403180622934018807b020a11340ab84e51312222c42081eb02d9055e784803080eb22344088c1d117900c603d88b90062041422687ff09ca222c42181a103d6262a018c2d306b2151472481570d361a8435183990cc2189c30d865b0596)))) (q (q (ReplayFast.packedGroup 6 0x1fca059c18d016605ac12e418d9f6a033c408880f06b641243e9416b804206d421c811d0a7a3e5c1e38459051633643408427129902ce28b8021036a3ed406785450d32311c350858b0d3619c48058dbb20860fdc14e8223031a05ac1bc8b7b07de077c1e381e701650636408818d101d06d6044853d20a102260448571019d02260448021023a14e42a286a10b1614f42b9816f1f1606fc0da85450d46196c350858b065a03820dfc81105d21f4a0dac1ad0bda3bb2044c5730042047429c816f011234440da4089902a02240d541b588723c4c2f68ab31f5a06a20d5cb81102d06a6194880c833f336422e402180420b820bac88d05d21f72064c4d3087208fc15182b71bad008621c85390a8a1a6c31b853d0af215cc010829d1d3605d406486810352067c12d809d105906a62a2869b0c6e15e42b98021053a05d40648f9702c5032606480ce82eb15e42b98021019e0a740ba8d070352097478d87c28353341c0c0cf970f5505d62b98021053a15e474d8175087214e40c08681033f31344124181819e3fac12e41758042096c2bc85731d36033c29e829d087214e40ba809d105a097478d88a082eb096c13685790a7a341c05f8175199231dc5e4417587a210ac09c40c984ba3c6c0ba40218ae60084412802101921e94747880c819315e406785450d32311c34d8647102e060440a4021819215e406785730a8a1a64623869b0c8e18dc0108175033e22ec0c088bc833f151434d86370ae6032401081750af2033c34c8c470c8e067c46588dd0d2a229a0cfc181119a38bc454418188023fd45fa8845187505d647588db119238bc45b40218872046c06485390042151434d863702c5032621c8539019205d408d8d070f56008611f8d3f0042264a0bac0c90f4a414c40640c98ae603240ba8825102a100440b41758af2033c68387c302d7055420087e304a6097442e889082ab1f94129825d10ba224a064c579019e15cc2a286990c7e1a842f1869b0c6e14f406488eb11b61fcc45b851b12a631a417c8f8f034e054e11481e4819315e406784390a72151434c8c4720163ad412e84b31b2a27a447681cd0192054c4f387aa82a7151434c8c472016097475a84b313d22a240fa40c99a0e07d411f80c8825314f4013411b835e0472004c009106104560048e0082230024663410d801216a204bc009012d03ee0048cd6802710e429c80131cc60d4423d4013823a203c29c8235047e09d414e8fbb1bae10e40098c4d01f6272c2f440fb90de08a43ec4013994a08fc34683b512760a1408d80130f4a005473283c7071102762378823092608d440780fb013a045207dc493023a208a04ec46d08de07340de81a719b633240d88a5b071a01045298111013a043407d811f86823652086c38d021a07ea07dc46f071a04a4250813904da0ac45f2409d813a11bc2368c01071a14e411f824b05f203ec08f89e904da2ca46a684a1025310a400a81848223151435085e303c61f4a086c11119aa128207dc215047e092c17c811f04da0a4459480fb021a05aa08fc38d04ee2f8c7a182b10941045666485e882270f4c00183d481f72d245a382f914bd03de5fc8cb317fd03be7c58fe881d3321c48940e385ca037e1698a428197155c032409f8aee05ba032c56f11f1013613e8119023e0582025c573034100ee1ae9048804b31dc575806900ca00ec5858025181e012c5ff804d0b4204cc4198b7680970094607806500762c2c5fc801918ee2bac1a483430096301c60585c5169d00961a7834517fe0094605404d821216ec09280e3165d00960048bf905720134032803b161633245ca802500d231dc575832b1a7a0bdc2d087df0c160b740928b2f035202bc2c0404b80122fe4575834906a20d3c1a18c071826303c60586d30576027c69e859d0252181c18484951d9e07f41488bed02ea343c025824b162e001a048c5371cc5023e0a180ca80e307c42648d9880df0b5c6dc903480d7392c709400981be3c1c07486c90da201ac34c8c470c8e002406f806f02de1afc0308c1d0db206ac36d406f801207c406f853d077215e42b986d9057a1ba428d8153053a0a7c42e86ce80db0c4455c84aa80d701ac36486470daa0454004898d0da101ae03586c900121b747cb86d080d7189c0cf86470dee045400486cb183a1b02004c00901be09747b28d668013097406f8f65001201ac08986e880d701ac36f86e51f6a1b72035c07100de3ba2004c0090dbe03a434d86710c4e037c037806b12321b342b987331ad21b0c683870c80d715c4038806f1dd21cea004c0e90d36002436e80df020a023c0358ecb01be041411f8dd706d6191c036807101220fdc1f383e50db502e60f685ec8123037c08286711ed612cc6bb86e280d7037c082853d0eb202446eb828b01be04144f98efb00d5024640f80df0a7a0a2c035c06d00d601bc5a18ad9030202e45b08b031a4e0444537408f8872037c08285350a7a01b4035806f05461d640478dd71e5609c412b8ad91686060405c8d270b79023e06f81050546023c0aa837f01dd023e06f853d00da01bc08e820f196e0a2c5a1400981be041407d800905461bec0488dd701de04741be808e81df15cc17080de8123037c07d853d036a2a62004c0e90d3600240da8090801303a434d80090123191c2b886e501be045436285732092) (q (ReplayFast.packedGroup 6 0x22da00fc4b7003d023608d801b0a6a031c08e8021035a124461f840b1719007e33986b30b69004600f8d2f0021022e456804d8af2068201dc173073603ea00dc0310076006c02685450d36198477f87bc8037006c049404d80621ec200dc03b020a013429e801b01160a8c11f808d0281022e01887aa803715cc01d86130062022c01d8571020a01343d582a3047e27ec765829504b22aa40f68151024609f40a4811918321e3c51e801b014a04b2049c0310f7100ee018853d0075024621d853d1f010136018804d0122134c3d288ff0f55024602680310ae6041430980ab0f55013601887b900621ec42a2869b1c721ffa01dc09501221e92018c03b0ae200c4024853d004e0a0c0828d2f0d7a001c13d880b103a070c3e94049820a125429e8f9703e228e4019820b194e12341418bbb15d6001c10b81911a262a1401e803e806701f40a28143016100c6018803b020a20346838033039e09ec2b985710a7a012428e85430d42162c0b781750579012650785430d42221444687dd0b160ba40b740318ae600ec0188896807715c401d853d00922bdc013803b1ca6268c57b8ecb047e0a8c29e808b0876259c08e80c9194e05040734049835222344478573009205bc01d8a4d112e1514351865b0d42162c44e8edd1ab608ac46183f702ee12cc11189e91bee065410181991c99012608e809a807715c44f68d07009215cc0b7889d111a00ec3ee4049854601244f6811d035a024c0458e53047e02ac4fd820303a20132024c9ed0a8a1a8c32d86a10b161a6c3238573011615c404c8e5305463b2c4d181e702760124050899511f603841ae88c08143151434d86710ae6028412e8433016502862a2869b0ce2191c0b7825d149a22f48328df109660fdc6aa9024809315cc4f685710132268c15185450d46196c350858b0d361ffc02480a111ae18dc330905b1c8628ca050c08b1c72028446740498ae627b42b880990ffe268c15185450d46196c350858b0d36022c02480cf01430d7c070409b912e223c526888c812715cc0498612813322742a286a10b16223c44b8a4d0996069c271888c812714f42b9811281232bdc3d54025826e0092045c5730a523c02040c457017d01de67e8f5c8093288413188ce802300140c5400d833a00263d58005803e25c42ba800506a60d3c00f83a301263a6c0e880090516241c48981050a76171c6828278801315c40068009003e0e8c74d81d0801b15d42bc80010309002600285790ae20024209801f1b3e0b1c1f98149001a14442848c1908bd00360a4801f08b6102c1094009800a002400f8575075204dc0488939020a244c1a989068013007c2ba80050ae200241d483ad077a0244000800d050608fc0da400d9aca417409c81af017a25d47644009803e15d4002857107560eb41de8001001202fc0988a1b020a1e82004c005075a04e400f8005075202442b88575000200141fb82830c5a0a743d086ad0f45001600f83a30af2127404983990116092c11f853b08b2143c21e843903a204540d78213134e02b46d380fd1d66042409a813101021e241a88343002233b40b78009001a2d9c0028b25082e2c8a002c00502ca03cc2dc859f15ba35343c98ea4801b001404c8077001a02a404d80a114b100360b280f30b7601244cc800c80ef2b0c1d7809b00ee16745908b3d121e0b6a04ccb850132044458e81730219044610b821b16bd0026458813f0436044458d8b7d013205cc004411182222c3c5778d4d166d0446054841702222ce209fcbc116c6105c5e14115803e117a045c01f0746022c74d81d28117007c22f801f0ae2041409f8e9b093a045410185750506244c7d1808b09da1e244834115803e15c408a413f803e07fc08ac97118f9024e00f84590a1210f408a8c150872143c049813f0aea1f0209fc10502a2173408e41158ae20aac2ba8579003e044c56583cc810304dc54a401f8ae2020408a8457035a06bc242801f029a08fc2c48993058e04fc12f8d3f05820b2209fc115003e053411f8457035e06b42c482c7199205a409f8197037e0d3c1a2838d114506fe09584890af2245c1e6419789e23cfc193414d822a04ac24281ad02d207442448105090a0a0c0a6401f822a05a424281ad03a204ac244801f050604140a6c197000d007e2788115025615e422b81af035a08fc2c48413093a04fc0b48f3f09d212141aa826505ea007c0a68e59018a0c9c3d7412b9f2e04aa09fc1151e6204fc08a8457189104fe68387ab027e06fc2a28d07090a15c411f81aa837f122468387c0827f341c3d58d070ad21224683813e832f065c3d041b58f8215140d5c699188e1a6c33887bb0f8640043de41979226070c3e241158912047460b87c082072b2c14540b39172097470988cc815702cc21c823f0042046c2c44059897210c4125854500b23c440be8fc718961a84081858b0bb63fc4055811481170414045418d8af2009a0b5c53d004205ac090802682d7008440d8813102a065c40840e7994a25b41c4409d816617b2009c53d013a004a059c1ad179d0226213838c8043008408e85390a8a1a6431f86a10bc602247da81b50166039c41282351992033c0d38517102a203c3e981ab045207dc200839d03ca0fb40de82f9083e0772073c4391e2606b468381df01ce2aca059cfb5019e022405989ab2092) (ReplayFast.packedGroup 6 0x3c2443b40679016147403d88110b5e204a025c04903420f1c024807b00ce20440338049009602e464886990c7e01ec251810500c221d402d88bb0cb201d2033c05d0092012c05c8c910d361984350858b0c4e06841698e3d085e04142bc895700cd012e02580488173012403d805d0a8a1a6c35086270b16068408288a1104a15e453988c900ce14442c640958ae60a241e88405054e22245f1404990fe039c05c80e5012a01742b8804900c20ef442f88670ea60382024c0e70172039429e809500ba381c05c8571112e01246d7885f10ae219c810803081cf15cc072c81b0f7221fc04a80610fda0414072829f121903962a08699188e225c4708c1d121a00c42008c88812b017429e801b020a234404a881b112e307407280310d36098c31b869511810396648895481970b7c49a409f80d22972043c38d00b90196052897e8063027c04388dd00ba00c4065887b07960f240b788cd01ca019204fc031013e021c065887b00b600c420a856f01f5021e018806500620f0c018805b0aee0174018816f02f2021c477857511ea0d7c065887b0aae10743298817188e224c7bd8273029e2a7a065c0310aea021c477803101963d8447840cb91ea032c3f2822901ce12d427086850ce23db40f380f511f2394c44940f5845212d461788928197032c073c23f1125032e47a825d00ba00c4065857702de0d7c13f808711de10ec29785150f6a2e4c1e48f6111e2329c3a68e6f11ba039c1718d0706d22ff2065c8f504ba017404388ef0f6a016c5c981a70fca08a402b81e50bca1a3c40b8d07181222f2043c03120121f94043887b0062032c47c87b50222348434286830cc2311c449811502de1b8446e80f5102e02c60f880b081eb00c406588f90f6a097400a80f51c82018407e88bc822b15dc01841118062032c47c84b911e212dc12e84b31126279c40b4087810e205a07dc8f9053e23744ac824c81e312dc12e4087810e23d43f28031019623e414f8afd01f612cc25b88f101e2224a07ec2d7119903ee3448f7a810f15d4018404d814a08c2018c04d11f215c4018404d81fa013447b8087020a03ec47740fd809a155c01887b500022162026c8f7010e01340184087912600c407e8087092a0014088408381060cea088c23f11ee151434c8c470d3619c40439001022223c2089c2af1b410446477808711ee151434d86710cc200c43da8039089e233467b88bc81fb021c24a80310f6a27c441b4087810e205a079c29d07c5021e07988ef112609743da88f70a8a1a64623851703e2029442e820b053a069c04340f38aae00c400087b481933e5c00240318192097401880fd11e900c607988f70f6a205c064810511f200c43c8808c81fb23dc2a28699188e145c6dd829d11ee205c0648155020903ce40b88f70192151434d86710cc21ed4454825d01e623bc0d3843319ca29b445e40f3860e23ba064c0fd11ea23bc08880c911ee03cc0d081db0ae6150447c8699188e08a43fb8f7b1d2a12cc089411181e623bc088802682271fec4f38804822323dc0d0857311f205f40ed8eb1096604444f388f0822323dc0d081db0a821a842c5807b12ca0436604805c81e703cc47780fd902e03ee7cb889281e7113401380f311ee23d407e801b01f623e207ec44d092603cc0d387b5126e23d403081571dda01741e3828b084e302c1ad88bc81f723dc02c81a70a8a1a842c588f1024e07c444940f391ee1514350858b0bc603cc47887e511ea14e422082291a42078425981bd153503ce7e388f6807f02940ab82311fae00fa077c1bd154503a625984b901d1038e16a805c81c30d7c79040dd847e17d2064c7d510b502f651e81a70a8a1a6c33081d90f723f1c70b87bb03d61ef205cc24b094502ce1bc8003072e3444059843d01ba07e2059c23f1bae3e02049c23f0a6a394c05c8514811703d40a5406b80d6382a02ec08b0aee22ac04987ff116e203c05e80c900ba022c45483fb11161eb40598575088235cc0f880a510ba082445984b3053a131a059c7ad011615d412e80c91152203c04988ad1166401c07a88a28127024c05988ae8193022c2b7808b01923d8405e40c9915a017404588b702de1eb42ba88b3111608fc0a3829b03ce203c60e825d01ea28b445140b39ec2022a04cc3fb0165017604c87df10e6148c14f80bd0116203c44587ad019222b402e82730d6a162c55082691a41032604585751a0e3e5c45980a104ba08a42f340bd812622ba04cc099116d024e04c88b70fbe02f4459880f08c2024c12840bd8aea022a059c36f0cd502662b7808a812712e457e8229053a222c42e823f185e0972045c8b50a8a1a64623869b0cc2203c04c87ad0126222c0f88f97115a022c058c85d014a0a7411884dd1c49022e049880f11163e5c45a808b09c9029603e823f1b323dd40a18d3a8133024c445880f1f2e24ca049c09301321eb2049c093089a24ca04cc8b50126151434d86710cc209742198e17034e222c12788b51116024c08285450d32311c34d867104ba08fc80088af0cc2390428b86a10b16228c0718a7f007222ca049c25d0f5a222c45a8093013222b40028105015a029445b40ad823a06bc0d6801b011a10f403c40a5916a024c04c88ad000a22cc6838c910d42162c7ff80a181de05ba04cc7a7105d024e45a825d0af222cc2b987df04a6))) (q (q (ReplayFast.packedGroup 6 0x3740188f2d1385037611f900d00e23f6451e40b19392163c4e8407b87ee15e41e389c90856100401881010f9501660d080378af2033a017c0590036003c464807b006e0414251801519221a6c323802f183a05b40188303012b355c09d8a06805f016401b800f124600dc0d0857900361134017407b80b200dc00a81a1020a15e400d800f127a26f44e08ddb097212cc4dc89e712c5016601b8015020a06842bc801b00b229cc2888d730966293404a86a10d32162c62388d709c2236c1568b5080b300dc0d0857900361134526802f124900de01b8a4d00b200dc03d80b101a3003c44640b1802a151434c8c470d36191c330800f047e21740f88d99053a04ec62584dd096612bc1818d57006230747128a3c80f7016403d801b002a00dc2a2869b0c8e003c4b4823f1b3204ec3e68c1d008e41040184059801e01ec2a2801b006e016434e888d047e097404288c9003f145c00f4085810a223202cc5450d3619840f484fb05ae034201bc037001e01ec4de89630036270402c89b90a2e151434e8015047e007c4dd885d01e6279a01bc07b11ae01ec3d8888f016200dc018825d0036151434d8671022e236a01bc07b0f62223c058823f0036151434d86710c8e198406e80e50e3228042198e41060a384c01b82cd03ce063c14d83751ff103962a286a10b161a6c072825c81bb01ec3d8888f016208fc2a286a10b161a6c330801b089a14f470b84511b8627fc500842f09f6066c4f788031a4203bc0fb40b1847e00542a2869b0c8e19846cc804d183a04ec02381a700620c0c773845080f7151434d866101ba069c00781111416151434d86610d32311c00a844d01361ebc03d80b1060d04462a2869b0cc203740d38e17002a1a64623800f089a026c3d8807b0162097206ec579002a003c51e85450d3a113404d823f009a01ec0b7825d01ba29340888f150061044611f85450d3619c47478a77053a163c46540dd8d46196c34c8c470d3619c445c8951037200c453b88ba80f7006c4cb40179c2e1ef2007c07b002e0374007807b002e037408c80150ae205bc3e18111053a21743d541198af2037400b807b001f003c3d540dd9a0e005200bc5450d36198418381a70ce2097400a843314da03740678c230f86005c12e807b0a8a1a8400a80dd019e293c259816f0d36198418381a70ce210cc536805d206e088c10381e71ab20c0c19c83451ed61eaa06ec571002e01ec2a2869b0cc20c1c0d3867104ba00542198a6d01ba04843d540dd8a7a05bc2a280310f5608fc3e181ab12a23cb41fd85390f620a7411e80dd06d62d5414540178a8a1a6c3308307034e19c412e8015086629b4350853d002e15e415e40178ae6162c0bd87c2801f033c2a286a10b161a6c330801503e208fc14d898d15ee1f842678c43002e28c4007842f08a2069c103822309c22a243e141118a8a1a646238c4b192a3cb42598110822b00640fa8f5c802b0054226853d0319005600a801b104a1e94409880d034220643098545047e29344a88031153a204200ac7a5101a113402580150c2604541bb8fdf0892111c4d840158f4a203421080310ae6005208ac7a5101a205408a900d0061045640c81a1101a005478b8d5e802b209464881150f4a20340d08819002a151411f8f2d07f6066c14e823d102a0a5c1b5853b0286360c5204115901a11341dc8815033608fc025402f98821a74017853d004e0454125853d05060a9c1d088a0822b092c29e8687020a123408a82bd02322c5c093411984960a0c15388a10fba0a7c11989a0822b14742a0869b0cc2092c29e8283054e1acc3438105034e225c45082bd111a1f746f78451053e08a4273832b09ba1abc56f4111941a00c2028c20900a20562080c14712f23b6c7de40ed8d22020a023c14303e203b41198046806700cc11840fd86ba3b2c09d8f030062268c3dc40938a6a024c151879102a103ee11f81ad03da267c80c409d847e02746eb40f58b7a016a073c1e70215039633886610866126472040e19a0e005206fca2f038a040206cc50f062901d6168904a8023012c008810503021e92036c05d086a0d0c07b401181720044025853d00ba01b4082843b01b20f1c06d836903be1d347ae807519f90366025810500da004429e805d051203641b48e670d3e1d341c640d98096041421d80b901b206547ae40d9809604143a6853d051202e402e80d9187e00f404440d981b202e47eb81b081b3012c08280110a7a0174034828701b234bc142808881b301841e9406d809604143c8806c81730474025409580363244509854080eb00f405c4011809614f402e801100ea041408e874d08763d7467e803d012a02e6141838c812b13ac08f4075809634bc0824011809614f4008406784522132025c04903420174251853d0096019c03d80e119221a6c31b807505aa2e3c82d8095006101d602588770a7a0174024806701c2012c03d828900360a7c06f82ab17c5019e025804900ce012c08280490946017403a80d901a634ec03d80e119221a6c34c8637188e02e47bd80df096639244c08d731132058c12487b281c3012403d804b003601740708f091291038600d851d119216bc46d40758342128c0bf810500ce37140b08073017214742a0869b0c6e03842d7905b00e903860d085790a3a150434d862701be22e465e88d68173) (ReplayFast.packedGroup 6 0x209c09d8bb31aea2852011c0191b9e161c1168a6880270084004802f009614f401385790a8a1a6c323823f000600f425584ad060607cc2c4803f1b9e01244d9802307a2004c03f40498636002201fc641052e00c44138f9a807b0084004802f009614f40138579047e000c2598039053a19045408839104e3ad441240398006312c434402f8042002c004853d087600047c0402180721e9400580090a7a00840958490804300246978038803f187c02e4015825634ba009c303062e00c441388a48017004c0018049001608fc017400b802600f4094801f007a002c00980090af214e42208515177a15c4181836b0a8a1a6c323800300422ad400a40218a72110428a857106d61514010816b0cdd005600a8030807b00242208f75005f000c009889680431a8c32d8699188e1a6c32380030062209c1ee8303177a35242598e7f1476276c76e8a4a802b209c1ee400b8012002c00a8013005d005600484411aba00242208f750136004e00484410a7a3ed400a80210a722b9c01e8573023a00fc41c85150426367c7ae8cfd022a004c1e0828a807f00540108009007a110401f883d05e20f0402e853d033e0a2c044403f847e046c406403d801234bc00480150042110408e803f035e00f44d48972807b007c08e803f007a06bc00c8009002a00847da844100621a047ae80591fbe07d202cc36900ba151434d8637001e08d429f87fd0d2a019a01fc01f023a002400a8fb5088201dc08e802100ba1514351865b0d36191c57384410a7a03540d6821302de0364178894f054a27ac181803107ee34d47f28a970831007e0058008802b3ed4004800f0a7a032c05c805d0022006c00a828302de0af41af801f199200fc1b481a3006233ac4128f97114100fe1c68fe308d6095477a89e8803f34bc0044015801202e40078fb500ba14f414185450d42178c15e81a70e9a022402781528013005429e801f033a005401f801f0012184a00ac0151f1a00fe02c807b007e005468387c280f700fc00f8015020a016403d80ab114101ee00a807b007e15e42a2869b0ce2246c48f89151c5a3db43e188a10606039a03dc105003e00c401f8579002a003c29e85450d3619c403d8021010a0af412e8fc1122902164f089e513ba08a4512407b803e047402c81af035a00fc03d80150f8501ee01f8015003e14f4450823f01562cd401a80d3011d016601f8015104900fe2bc803f001d007e01c801500062434007801f007f033c129825c803f15e400f402f8006206a00fc105002a00fc00f802f01da151411f8699188e01ec02c80311d1e051c14e8d9d07e101ee001890c80b31a7400183fb03363d8c1ef805900c227141828a1680b327e418289b6807f000c608402f800623ea00ac0150ae605ba00ac1050a8a1a842c5801b0a7a0054063803f004215c4017811d00b205d444e4059835a02cc0e88092807f00542b880390036031c20a81050006225c47080cf01fa0384460403980061ee200fc003112d005620a8612801f1f4c00a87dd1f2e003a00bc01b15ee004200ac00f0fba005400f84150a7a001400b8011013a03ec0e88039101214d415180ad0166054201cc01700221514350858b0fba003c04e805d000a1fbc00f8a1d0fd5005e00a801b0fe5005600780150fba3e5c12e851719221a6462380150fba003c00280170fdd00563ee801f082a005401c803118361e6201cc01f07f600543ee841519223ff43568eb50d361a8c1ab829d0442191c32d8db70152059c19c830307ba0f841ba813d0b96025c0af86ba802b003c08e87dd0f360054018803900b900560a380148073007c00784150a7a33ac7fe87ef033a0c2a017c53d1f1e332402e80211736124408180f6803f000c3f487e70af21fbc3e985730fba3e5c2a28699188e1fcc12e8517002f1b1c6dd401584de32fa007c7e900070054001850f003e00e42a2869b0cc2003c00f8a3d034e005a00fc03f034e000c00a802f003e142c00783790a26055c586805906ee143c103820b00fa30fc0d28445133e15c42bc84f309de104c12e8959092d007e0f3801f0a8a00bc0018379006200540ab869b0ce2120c709825c807f151434d8661007e007a02cc02f0006005408281570945000e226804b005e0e5c29e800f00b228f401780db0516000c2bc842700ba01a474484348007005402c800f147a00bc29e80031dd901662a2869b0cc2007c0d3803f88aa0b4c02e40399eea1eaa01bc31d1105007e068800f005e14f400a80d7006e00e40828545047e1a6c350869d0cc2191c01f8e17003e069c51e88c91d96268c09d8031149e12cc7b583f7190622ea01fc25d007300dc226803900960054017844d047e366401f802f001e28f45018fd71f220e5a01cc01509b614f40d08af70af500de01b800f0ae2021201bc037001e232201bc0d1006e003c017853d002a035c02c8c910d46196c01c89c913a2044c0584039820a324434c8c470d3619c42ab800f005e113429e801501ae1a4406e86ad00f60fdc5938d79017a00e40e040dd801e00bc29e801501ae0414348823f19221a64623869b0ce2191c330829d1cb20a5409d81e701ba385c5939065034e156451e8039028e238c641803081bb271c4e78cf5006238443e4407b938e163c4e74059801e00bc29e801501ae016442e829d0d5a312c259898100f6)) (q (ReplayFast.packedGroup 6 0x2ffc0078bf8801709fc1a18c0b001a2fe2000c3bb00160eec030803707760002009c01700030004010401186020172007c2f900b9003617e805c8013015c02e400586be0172001c37702b500060058d07000200140b74001800215c415e80190052097420a835d000602dc00f800b1fba014a001c0010052097400880090c6e000c0058f4b00623d1c02e4009800215c415e80230d0a0432002c5730001000e00f80111c5e0172000c001057a005c0028029002d000600b8003001e002400080170052003412e40038032136c00480010052000c012805c8013003c0138019002e00ac15e8009087200a412e8003005e004c11f809d002200cc0188973003e01740e58e2e80670c1402e8ac11daa01d2017c523057a006402e835b053e15fa015c0171f2e0012004c039002e003c26d814f04ba002425c84db004600ac617823f00250036045800a800b002c2b8800f001a15e40b7803d00221a442128031000a0a6414a813b047e3f540094005801a1a4421280310ae215e401e8011064605bc12e8005000210cc00781e7005e004c291829f013208ec11b813b08e100be0068691084a00c42b88579007a00440b7825d000a0004219800f1cb2020c09d806b003100a601482bd001a043c4e640298016136c01780290606011c5f7402f89b61784017800f14722bdc01980390026069c0118c39001100be34281f1009234840044029805200c43308647005e003c7d3801f00c20254008402f9f2e000451c8033128e00e2014cc1d001500961ad800f15821a0c62382d30b0a0974012829d1ef6005c42e8012804b0d6c54184fb0afd006e05a805c801b15c4006801b0af200f200dc00d01ae15e400d85710ab600e4755823f05363e5c09d8001086200a411881a7099a12bc181831d006200941f0865d0c9100a600d800d004e3aac11f829b014a1dd46a28205008200a40a480710c7617dc0c980c509d2417401a4029801a15c400d80271d5602943ba8f971fb500362b8800b0052003402682aa8053006c006820b00e6009c12e8005000215c401480310bae04ec0088019060a01ba014c00b058e042a006c571001900561ac805c801b009c00d8579053a003400a800f0ab600e400081a7086200bc0b784530016197c60e8c4711aa00c2006c005001600340a38c6704de06da006c027034e097400280010062003409d801100320dbc46f400d8016006c006829b005201f45c54029800a09140db40279a0e002a00dc01b04020a44006803e8037002c00d803105220034014815c803707c4013800500ba07b4006800b000209740f3801b041a01cc01d8018804f0a440068026805307c414681ed05220acc11c807d07e200a44c9834b069e0b2201fc15d001500ee21983051c260b4c6c84027954a002a00dc203036e010c028400d9d5615e400d8017047e0a8c2fc822302ee0a740c280c9004e0004007816f04ba003415a804b0022180c0418dbf0c8e19c400c801f14ee3c9c0184027847e07c4266855b13023dd40e885091561006e2bc8e79002e002c2b882ab00ca15e401d85710192341c01f825d001a012c02a8ee50062000402e802717e62fdc1ec83051c3a006a02ac34f010d012e1a5830c807f15e40998186807715e40c381330af2061401f857101920d1c1b2834506820aac125803b001a07c4257403b8686009c5e58bf117f62fdc53e82151e8631640518b29160e02bc01d403f8ae20aa201ec00b001b018400680170242104c24e8834801b005c00c8061009600fc12e800d000210cc30a801f04ba00c40128373060a34dc11b803c80a71854018404b802e003412e80010866012c030823f201a009401ec03104ba00f400780190c96193429083050cda1adc2af8dcb093d012e030801e800300044854049800203a201fc001045d00f600080a6807300044894037800220fa01ac0010f4100be0008cca804f00041fe402580020982011c001129500860008822803f0004474401b800226fa00cc001118d005e000889e80270004443401180022362007c0011241002e00087c0801300043f840038002248407882bc800300042a286a10b16003c0108d070012004c005888d1132007c450400180060084004853d00020af2001c0030026225a007c01310190026009880d0036004401085730036031c29e80090a1e3bb2004c0210012006c009800f006e1492007c0090042006c2b88017001614f424885350ae6031c00783d3004a00640ab8cfa803326944cf8a6904022f2200bc53d08760232009c009002615c4005853d002e024401340138042002c004800f000614f402e802f091e012c2a286a10bc6004c60e81f1009a02940d3897f130e088c0f081e500aa014c11985790fb600647ba80d70a1e27aa00cc4950fb6209c5e385a315f1004e017804b047e002429e800b0026142422481d1003205041878aa6803300bc025800b00420024009844903a2111c287853d004e15e40d9848f001e00646e780231a7601e416c803507a1006600c800900261124223850f004200bc025853d004e15e42578987069626c44f5401980261424287802f009608fc25984a5053a00e2009c009005e14f401384cd005e012c11f800b0042004c00c81d1001214f401385790366151434d8647091e003c00184ab095a0c0c1a480230c820a5c0a080310696) (ReplayFast.packedGroup 5 0xcc014801f005601b4000801700d1000600080250f72000c1ab8049009e00443d84003805e008402687be8003000c00d8001006201a2001c003068600bc00680048007000c007800580562fe2001c02b17fd00060008003000a000c000803b024a001c11f8dd504f1001e0018c77025e3bc419240058056002a001c021079e000401d80df0086226c154823f008209e40018b5d1c12267c0a58018800300840008007006200fc07f801d0bba25bc00281cf0056008c80a879a800f00ac0008007000a008c08380c300520aac6e98f690fea2fb2003c00103aa00e45a68e56800b018c000c01f02de0084009801f004e00140008031000e08a41198034800f00840038233030e03e4410400786d202840174005804e0084009801f005a0f3c0038369007a00bc0048015000a27244a180eb013d001e009801f004e00b4010806900962c5c00f8013000e009c01683cf004200e41198069030e38ac72b8bd70ea100b60108037162e01141b48233002e38ac1a18821045200b2022c021005e00140608021014100de0108233002e00ac82e403580562f4a013c00700421fbc002802f00560d0c23e8039068e009a00dc02b1509001e00f8021000e00d43f34007805200d43f78005005e0aac0ea802b0466006c0038bed165e41345428bd318fe08740b88cd5014604242df403580360754025402d808e2f340078bca803701a40098017825e04cc63b8160802700dc01a80690042005c00f8037006a062407a8035031200040e4804505ea021c00d8233068e004c39f4017806e00d400f81890042005c012804900a216f42fd8db10466299c39f801b005a2982028c03500b5012e0158022809300d40344017806e00d40348037002e011601a8a19039d005e01b801f004200d40c485bd004a2c5c11980170ea100f601a83690e9600ba01bc0210f7e0114024879b0042014401b804b025e08cc0ea905d14ce00f40404037807210e401b80bf16150146066804b803e012c017804d800a05ba025c01f008a00840c28b310271011600f8044809300ac3d887b901c62fe2022c18900d2017c02d402d8686003401740138e86001c022802d08c63982005c00b0025011e0c18012808706ec00940419f5e004a01fc3bf002500f62a68012807714bc00940398a56004a01bc487002500d61e480128067154c00940318786004a017c0130a9e302a00dc0130036155405d82eb001e2db2015c54f0025004607180111b6a1862014c56f0025009e00981d51cae143c7a840259ec2004a011c23320b900862ba8012803f15dc00940198a262eb200bc97b0ac1002e13f8a850016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26632 : (runProg 6 (evenMask 217) (s26632,get4 s26632 0) p26632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s26632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5146 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,Z5785,Z1105,Z1105⟩,⟨Z2413,(R Z7753 u28 28),Z2413,Z2413⟩,Z3613⟩,⟨⟨Z292,(R (R Z5322 u26 26) u90 90),Z292,Z292⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6843 u28 28),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2664,Z3825⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5400 u26 26) u90 90),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7097 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2945 57),(R Z4471 u100 100)⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z5655 u100 100),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2123 121),(R Z7467 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3321,Z4852⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5817,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R (R Z7810 u52 52) u98 98),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3666⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5339 u26 26) u29 29) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1579 u29 29),Z6887,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2745 u61 61),Z3862⟩,⟨⟨(R u108 Z579 108),(R (R Z5417 u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1922 u69 69),(R Z7225 u52 52),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3030 57),Z4607⟩,⟨⟨(R u65 Z854 65),(R Z5692 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2213 u44 44),(R Z7590 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3375,(R (R Z4919 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5247 u22 22) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1276 121),Z5849,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2544 121),Z3719⟩,⟨⟨(R u65 Z424 65),(R (R Z5367 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z6912,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2843,(R Z4083 u14 14)⟩,⟨⟨(R Z625 u29 29),Z5459,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z7322 u28 28),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4735 u14 14) u26 26) u90 90)⟩,⟨⟨Z921,Z5716,Z921,Z921⟩,⟨(R u108 Z2275 108),(R Z7662 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3430,(R (R (R Z4950 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z5293 u22 22),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1375,(R Z6783 u28 28),Z1375,Z1375⟩,Z2613,Z3776⟩,⟨⟨(R Z487 u90 90),(R (R Z5384 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1765,(R (R Z6993 u28 28) u98 98),Z1765,Z1765⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4297 u26 26) u90 90)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5531 u29 29) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z2052 u39 39),(R Z7424 u28 28),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4790 u26 26) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5749,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7725 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3509,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5189 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5793,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2430,(R Z7760 u28 28),Z2430,Z2430⟩,Z3633⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5326 u26 26) u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6848 u98 98),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2703,Z3829⟩,⟨⟨Z546,(R (R Z5405 u26 26) u90 90),Z546,Z546⟩,⟨(R Z1894 u39 39),(R Z7130 u28 28),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z2955 121),Z4523⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5662 u100 100),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2131,(R Z7491 u28 28),Z2131,Z2131⟩,Z3333,Z4869⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5210 u22 22) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1200 32),Z5822,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2498 108),Z7824,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3675⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6891 u28 28),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2764,Z3868⟩,⟨⟨Z583,(R Z5424 u29 29),Z583,Z583⟩,⟨Z1931,(R (R Z7249 u28 28) u98 98),Z1931,Z1931⟩,(R u121 Z3045 121),Z4627⟩,⟨⟨Z868,(R Z5699 u100 100),Z868,Z868⟩,⟨(R u108 Z2220 108),(R (R Z7595 u28 28) u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3385,(R (R (R Z4937 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5257 u22 22) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1282 u90 90),Z5857,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2551 121),Z3737⟩,⟨⟨(R u65 Z431 65),(R (R Z5372 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1706 u98 98),Z6925,(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R Z2851 u39 39),(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨Z644,Z5472,Z644,Z644⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7355 u28 28),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u128 (R u108 Z3103 108) 128),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩,⟨⟨Z942,Z5722,Z942,Z942⟩,⟨(R u108 Z2284 108),(R Z7688 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3445,(R Z5008 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R Z5302 u22 22),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1379,(R Z6804 u52 52),Z1379,Z1379⟩,Z2643,Z3784⟩,⟨⟨(R Z492 u90 90),(R (R Z5388 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1788 u39 39),(R Z6998 u28 28),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u128 Z2909 128),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5541 u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z7434 u28 28),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3255,(R (R Z4794 u26 26) u90 90)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5753,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2336,(R Z7736 u28 28),Z2336,Z2336⟩,Z3521,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z5799,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u103 Z2444 103),(R Z7767 u28 28),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3645⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5331 u26 26) u29 29) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1487,(R (R Z6861 u52 52) u98 98),Z1487,Z1487⟩,(R (R Z2717 u84 84) u100 100),Z3833⟩,⟨⟨Z557,(R (R Z5409 u26 26) u90 90),Z557,Z557⟩,⟨(R u103 Z1900 103),Z7158,(R u103 Z1900 103),(R u103 Z1900 103)⟩,(R u121 Z2962 121),Z4551⟩,⟨⟨(R u1 Z823 1),(R Z5673 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7522 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351,Z4882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5224 u22 22) u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5831,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u57 Z2509 57),(R Z7840 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1614 32),Z6895,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2770 u118 118) u125 125),Z3882⟩,⟨⟨(R u108 Z588 108),(R Z5429 u29 29),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7256 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3055 121),Z4651⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5705 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z2224 108),(R Z7609 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3413,(R (R (R Z4942 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z155,(R Z5274 u22 22),Z155,Z155⟩,⟨(R Z1363 u28 28),Z6716,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3757⟩,⟨⟨(R Z462 u14 14),(R (R Z5376 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1723,Z6940,Z1723,Z1723⟩,(R u103 Z2859 103),(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨Z679,Z5492,Z679,Z679⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z7361 u28 28),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u128 Z3115 128),(R (R (R Z4768 u22 22) u26 26) u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5735,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z7694 u28 28),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3470,(R Z5040 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,(R Z6829 u28 28),Z1386,Z1386⟩,Z2652,Z3803⟩,⟨⟨Z515,(R (R Z5392 u26 26) u90 90),Z515,Z515⟩,⟨Z1805,Z7016,Z1805,Z1805⟩,(R u128 Z2921 128),Z4355⟩,⟨⟨(R u7 Z722 7),(R Z5568 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2093 57),(R Z7447 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 (R u126 Z3292 126) 128),(R (R Z4798 u26 26) u90 90)⟩,⟨⟨Z1058,Z5759,Z1058,Z1058⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7741 u28 28) u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3547,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5806,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7777,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3653⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5335 u26 26) u29 29) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6876 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2740 u54 54) u61 61),Z3858⟩,⟨⟨Z575,(R (R Z5413 u26 26) u90 90),Z575,Z575⟩,⟨(R u103 Z1908 103),(R Z7192 u28 28),(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u57 Z3020 57),Z4585⟩,⟨⟨(R u65 Z847 65),(R Z5685 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2189,(R Z7578 u28 28),Z2189,Z2189⟩,Z3357,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5228 u22 22) u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1250 57),Z5837,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2535 121),Z3710⟩,⟨⟨(R u65 Z415 65),(R (R Z5363 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2830,(R Z3973 u14 14)⟩,⟨⟨Z593,(R Z5452 u100 100),Z593,Z593⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7269 u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u121 Z3059 121),Z4683⟩,⟨⟨(R Z915 u90 90),Z5712,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z2269 108),(R Z7649 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3424,(R (R (R Z4946 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z5286 u22 22),Z162,Z162⟩,⟨Z1369,Z6726,Z1369,Z1369⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3761⟩,⟨⟨Z477,(R (R Z5380 u26 26) u90 90),Z477,Z477⟩,⟨Z1732,(R Z6972 u28 28),Z1732,Z1732⟩,(R Z2873 u87 87),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R Z699 u94 94),Z5508,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2041,(R Z7390 u52 52),Z2041,Z2041⟩,Z3231,(R (R (R Z4785 u26 26) u29 29) u90 90)⟩,⟨⟨Z971,Z5741,Z971,Z971⟩,⟨Z2306,(R Z7707 u98 98),Z2306,Z2306⟩,Z3498,(R (R Z5072 u22 22) u84 84)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z5318 u26 26) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1391,(R Z6837 u52 52),Z1391,Z1391⟩,Z2660,Z3821⟩,⟨⟨Z523,(R (R Z5396 u26 26) u90 90),Z523,Z523⟩,⟨Z1822,(R Z7034 u52 52),Z1822,Z1822⟩,(R Z2927 u118 118),(R Z4391 u29 29)⟩,⟨⟨(R u32 Z777 32),(R Z5579 u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u121 Z2115 121),(R Z7452 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 (R u126 Z3304 126) 128),(R Z4842 u100 100)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5775,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2402,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2402,Z2402⟩,Z3575,(R Z5095 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5153 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5788,Z1108,Z1108⟩,⟨(R Z2425 u39 39),(R Z7754 u28 28),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3615⟩,⟨⟨Z293,(R (R Z5323 u26 26) u90 90),Z293,Z293⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6845 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2665,Z3826⟩,⟨⟨(R Z543 u67 67),(R (R Z5401 u26 26) u90 90),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1871,(R Z7108 u28 28),Z1871,Z1871⟩,(R u57 Z2946 57),(R Z4487 u100 100)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5656 u100 100),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u121 Z2125 121),(R Z7472 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323,Z4856⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5206 u22 22) u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,Z5818,Z1182,Z1182⟩,⟨(R u108 Z2487 108),(R Z7811 u98 98),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3670⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1592,Z6888,Z1592,Z1592⟩,Z2757,Z3863⟩,⟨⟨Z580,(R Z5420 u29 29),Z580,Z580⟩,⟨Z1924,Z7233,Z1924,Z1924⟩,(R u57 Z3031 57),Z4611⟩,⟨⟨(R u65 Z856 65),(R Z5695 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z2216 108),(R Z7591 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3378,(R (R Z4920 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5248 u22 22) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),Z5850,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2547 121),Z3722⟩,⟨⟨(R u65 Z427 65),(R (R Z5369 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),(R Z6915 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2847,(R Z4107 u14 14)⟩,⟨⟨Z631,Z5461,Z631,Z631⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7333 u28 28),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4746 u14 14)⟩,⟨⟨Z926,Z5718,Z926,Z926⟩,⟨(R u108 Z2278 108),(R Z7664 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3437,(R (R (R Z4951 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5295 u22 22),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1376,Z6788,Z1376,Z1376⟩,Z2632,Z3778⟩,⟨⟨(R Z489 u90 90),(R (R Z5385 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1773,(R Z6994 u28 28),Z1773,Z1773⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5532 u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2053 u39 39),(R Z7426 u98 98),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u128 Z3244 128),(R (R Z4791 u26 26) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5750,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7733 u28 28) u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3512,(R (R (R Z5079 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5794,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u103 Z2438 103),(R (R Z7761 u28 28) u52 52),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3635⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5328 u26 26) u29 29) u90 90) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6849,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R Z2713 u100 100),Z3830⟩,⟨⟨Z547,(R (R Z5406 u26 26) u90 90),Z547,Z547⟩,⟨(R Z1897 u39 39),(R (R Z7135 u28 28) u52 52),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z2956 121),Z4527⟩,⟨⟨Z811,(R Z5667 u100 100),Z811,Z811⟩,⟨Z2136,(R Z7499 u52 52),Z2136,Z2136⟩,Z3335,Z4875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5215 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1205 u22 22),Z5825,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7825 u52 52),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3677⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6892,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R (R Z2766 u118 118) u125 125),Z3875⟩,⟨⟨Z584,(R Z5425 u29 29),Z584,Z584⟩,⟨Z1937,(R Z7251 u28 28),Z1937,Z1937⟩,(R u121 Z3046 121),Z4635⟩,⟨⟨(R Z887 u22 22),(R Z5701 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 Z2221 108),(R Z7596 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3386,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5261 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1341,Z5861,Z1341,Z1341⟩,Z2556,Z3738⟩,⟨⟨Z436,(R (R Z5373 u26 26) u90 90),Z436,Z436⟩,⟨Z1715,Z6926,Z1715,Z1715⟩,Z2852,(R Z4215 u22 22)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5479,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z7357 u28 28),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u128 Z3104 128),(R (R Z4756 u84 84) u100 100)⟩,⟨⟨Z943,Z5729,Z943,Z943⟩,⟨(R u108 Z2287 108),(R (R Z7689 u28 28) u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3446,(R Z5009 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5305 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1381,(R Z6808 u28 28),Z1381,Z1381⟩,Z2645,Z3787⟩,⟨⟨Z503,(R (R Z5389 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1790 u39 39),(R (R Z6999 u28 28) u52 52),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2910,Z4325⟩,⟨⟨(R u7 Z716 7),(R Z5550 u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,Z3257,(R (R Z4795 u26 26) u90 90)⟩,⟨⟨(R Z1049 u29 29),Z5754,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2339,(R Z7738 u28 28),Z2339,Z2339⟩,Z3524,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z5800,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2450 u79 79),(R (R Z7768 u28 28) u52 52),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3647⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5332 u26 26) u29 29) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1490,Z6866,Z1490,Z1490⟩,(R (R Z2718 u84 84) u100 100),Z3835⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5410 u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1902,(R Z7172 u52 52),Z1902,Z1902⟩,(R u121 Z2963 121),Z4555⟩,⟨⟨(R u65 Z840 65),(R Z5679 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7528 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3352,Z4886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5225 u22 22) u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5832,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2512 57),(R Z7842 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6896,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2825,Z3883⟩,⟨⟨(R u108 Z590 108),(R Z5449 u100 100),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7262,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3056 121),Z4659⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5706 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z2225 108),(R Z7630 u52 52),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3415,(R (R (R Z4943 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z157,(R Z5277 u22 22),Z157,Z157⟩,⟨(R Z1364 u28 28),(R Z6721 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2585 u54 54) u58 58),Z3758⟩,⟨⟨Z467,(R (R Z5377 u26 26) u90 90),Z467,Z467⟩,⟨Z1724,Z6941,Z1724,Z1724⟩,Z2862,(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z680,Z5493,Z680,Z680⟩,⟨(R u103 (R u71 Z2023 71) 103),Z7365,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u128 (R u108 Z3116 108) 128),(R Z4778 u22 22)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5736,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z7695 u28 28) u52 52),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3471,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5315 u26 26) u90 90) u100 100),Z247,Z247⟩,⟨Z1388,(R Z6831 u98 98),Z1388,Z1388⟩,Z2655,Z3805⟩,⟨⟨Z518,(R (R Z5393 u26 26) u90 90),Z518,Z518⟩,⟨(R u103 Z1808 103),Z7022,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u128 Z2922 128),Z4359⟩,⟨⟨(R u7 Z723 7),(R Z5570 u29 29),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),(R Z7448 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 (R u126 Z3293 126) 128),(R Z4824 u29 29)⟩,⟨⟨Z1067,Z5761,Z1067,Z1067⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7742 u28 28) u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3550,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),Z5810,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7800 u98 98),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5336 u26 26) u29 29) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6884,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z3859⟩,⟨⟨(R u108 Z576 108),(R (R Z5414 u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u103 Z1909 103),(R Z7194 u98 98),(R u103 Z1909 103),(R u103 Z1909 103)⟩,(R u57 Z3021 57),Z4587⟩,⟨⟨(R u65 Z849 65),(R Z5686 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2207,(R Z7586 u52 52),Z2207,Z2207⟩,Z3359,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5230 u22 22) u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1251 57),Z5842,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2538 121),Z3712⟩,⟨⟨(R u65 Z418 65),(R (R Z5364 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),Z6901,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2832,(R (R Z4049 u14 14) u84 84)⟩,⟨⟨Z599,(R Z5453 u100 100),Z599,Z599⟩,⟨(R (R Z1974 u110 110) u118 118),Z7278,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3060 121),Z4711⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5713,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z2271 108),(R (R Z7650 u28 28) u52 52),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3425,(R (R (R Z4947 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5289 u22 22),Z163,Z163⟩,⟨Z1372,(R Z6738 u28 28),Z1372,Z1372⟩,(R (R Z2608 u118 118) u122 122),Z3762⟩,⟨⟨Z479,(R (R Z5381 u26 26) u90 90),Z479,Z479⟩,⟨Z1734,Z6976,Z1734,Z1734⟩,Z2878,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5521 u29 29) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z2042,(R Z7413 u28 28),Z2042,Z2042⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4787 u26 26) u90 90) u100 100)⟩,⟨⟨Z973,Z5742,Z973,Z973⟩,⟨Z2310,(R Z7709 u98 98),Z2310,Z2310⟩,Z3501,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5319 u26 26) u90 90),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1392,(R Z6839 u28 28),Z1392,Z1392⟩,Z2661,Z3822⟩,⟨⟨Z529,(R (R Z5397 u26 26) u90 90),Z529,Z529⟩,⟨Z1825,(R Z7036 u52 52),Z1825,Z1825⟩,(R u57 Z2939 57),(R Z4399 u29 29)⟩,⟨⟨(R u32 Z778 32),(R Z5580 u29 29),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u121 Z2117 121),(R Z7463 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R Z3315 u96 96) 128),(R Z4846 u100 100)⟩,⟨⟨(R Z1074 u69 69),Z5776,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2404,(R (R Z7747 u28 28) u98 98),Z2404,Z2404⟩,Z3606,(R (R Z5107 u29 29) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5167 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5790,Z1114,Z1114⟩,⟨Z2428,(R Z7756 u28 28),Z2428,Z2428⟩,Z3619⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5324 u26 26) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z6846 u28 28) u52 52),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2693,Z3827⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5402 u26 26) u90 90),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1879,(R Z7128 u28 28),Z1879,Z1879⟩,(R u57 Z2947 57),(R Z4499 u100 100)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5657 u100 100),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2126 121),(R Z7486 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326,Z4857⟩⟩,⟨⟨⟨Z35,(R (R (R Z5207 u22 22) u26 26) u90 90),Z35,Z35⟩,⟨(R u32 Z1187 32),Z5820,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u128 Z2490 128),(R Z7816 u98 98),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3671⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6889,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2758,Z3864⟩,⟨⟨(R u108 Z581 108),(R Z5421 u29 29),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1925,Z7235,Z1925,Z1925⟩,(R u57 Z3033 57),Z4619⟩,⟨⟨Z859,(R Z5696 u100 100),Z859,Z859⟩,⟨(R u108 Z2217 108),(R Z7592 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3382,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5250 u22 22) u100 100),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u121 Z1279 121),Z5851,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2548 121),Z3733⟩,⟨⟨(R u65 Z428 65),(R (R Z5370 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2848 u39 39),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z632,Z5462,Z632,Z632⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z7353 u28 28),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4749 u14 14)⟩,⟨⟨Z938,Z5719,Z938,Z938⟩,⟨(R u108 Z2280 108),Z7675,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3441,(R Z4964 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5296 u22 22),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1377,(R Z6791 u52 52),Z1377,Z1377⟩,(R Z2635 u52 52),Z3780⟩,⟨⟨(R Z490 u90 90),(R (R Z5386 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1779,(R Z6995 u28 28),Z1779,Z1779⟩,(R (R Z2903 u52 52) u64 64),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5534 u29 29),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 Z2059 103),Z7428,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u128 Z3246 128),(R (R Z4792 u26 26) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5751,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2321 u61 61),(R Z7734 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3515,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5796,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2439,(R Z7762 u28 28),Z2439,Z2439⟩,Z3642⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1484,Z6851,Z1484,Z1484⟩,(R Z2714 u84 84),Z3831⟩,⟨⟨Z548,(R (R Z5407 u26 26) u90 90),Z548,Z548⟩,⟨(R u103 Z1898 103),(R Z7146 u98 98),(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u121 Z2957 121),Z4539⟩,⟨⟨(R u1 Z814 1),(R Z5670 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7512 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3337,Z4876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5218 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5827,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u128 Z2500 128),(R Z7830 u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3689⟩,⟨⟨Z387,(R (R (R Z5357 u26 26) u90 90) u100 100),Z387,Z387⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6893 u98 98),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R (R Z2767 u118 118) u125 125),Z3880⟩,⟨⟨(R u108 Z585 108),(R Z5426 u29 29),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7254 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3047 121),Z4639⟩,⟨⟨Z897,(R Z5702 u100 100),Z897,Z897⟩,⟨(R u108 Z2222 108),(R Z7597 u98 98),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3388,(R (R (R (R Z4940 u14 14) u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5265 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,Z2560,Z3739⟩,⟨⟨Z440,(R (R Z5374 u26 26) u90 90),Z440,Z440⟩,⟨Z1718,Z6927,Z1718,Z1718⟩,(R u103 Z2854 103),(R Z4239 u22 22)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5480,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7359 u28 28),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u108 Z3105 108),(R Z4761 u84 84)⟩,⟨⟨Z958,Z5730,Z958,Z958⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7690 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3447,(R Z5011 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5308 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,(R Z6816 u52 52),Z1384,Z1384⟩,Z2646,Z3789⟩,⟨⟨Z512,(R (R Z5390 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1791 u39 39),Z7003,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u128 Z2912 128),Z4327⟩,⟨⟨(R u7 Z719 7),(R Z5565 u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2086 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3263 u125 125),(R (R Z4796 u26 26) u90 90)⟩,⟨⟨Z1054,Z5755,Z1054,Z1054⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7739 u28 28) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3545,(R (R (R Z5084 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),Z5802,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2454,(R Z7769 u98 98),Z2454,Z2454⟩,Z3649⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5333 u26 26) u29 29) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6867 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2719,Z3837⟩,⟨⟨Z573,(R (R Z5411 u26 26) u90 90),Z573,Z573⟩,⟨Z1903,Z7179,Z1903,Z1903⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4559⟩,⟨⟨(R u65 Z843 65),(R Z5680 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z2166 108),(R (R Z7529 u28 28) u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3353,Z4888⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5226 u22 22) u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5833,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2515 57),(R Z7852 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3696⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6898,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,Z2826,Z3884⟩,⟨⟨(R u108 Z591 108),(R Z5450 u100 100),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7266 u98 98),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3057 121),Z4663⟩,⟨⟨(R Z913 u84 84),(R Z5707 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2230,Z7637,Z2230,Z2230⟩,Z3417,(R (R (R Z4944 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5278 u22 22),Z160,Z160⟩,⟨(R Z1366 u28 28),(R Z6723 u98 98),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3759⟩,⟨⟨Z470,(R (R Z5378 u26 26) u90 90),Z470,Z470⟩,⟨Z1726,(R Z6961 u28 28),Z1726,Z1726⟩,(R u103 Z2863 103),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z683,Z5498,Z683,Z683⟩,⟨(R u103 Z2024 103),Z7367,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u108 Z3117 108),(R Z4781 u22 22)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5737,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7696 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3472,(R (R Z5065 u22 22) u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5316 u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1389,Z6832,Z1389,Z1389⟩,Z2657,Z3806⟩,⟨⟨Z519,(R (R Z5394 u26 26) u90 90),Z519,Z519⟩,⟨(R (R Z1815 u67 67) u100 100),Z7024,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2923,(R Z4379 u29 29)⟩,⟨⟨(R u7 Z725 7),(R Z5571 u29 29),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2102 57),(R Z7450 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u128 (R u126 Z3301 126) 128),(R Z4838 u100 100)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5766,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2347 u125 125),(R (R Z7743 u28 28) u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3560,(R (R Z5088 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5815,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7801 u52 52) u98 98),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5337 u26 26) u29 29) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z6885,Z1553,Z1553⟩,(R (R Z2743 u54 54) u61 61),Z3860⟩,⟨⟨Z577,(R (R Z5415 u26 26) u90 90),Z577,Z577⟩,⟨(R u103 Z1911 103),(R Z7200 u52 52),(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u57 Z3022 57),Z4595⟩,⟨⟨(R u65 Z851 65),(R Z5687 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2210 u44 44),(R Z7588 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3372,(R (R Z4910 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5231 u22 22) u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5846,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,(R u121 Z2541 121),Z3713⟩,⟨⟨(R u65 Z421 65),(R (R Z5365 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R Z6909 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2836,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5454,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7290 u52 52),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3071,Z4727⟩,⟨⟨Z917,Z5714,Z917,Z917⟩,⟨(R u108 Z2272 108),(R Z7651 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3427,(R (R (R Z4948 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5290 u22 22),Z164,Z164⟩,⟨Z1373,(R Z6754 u28 28),Z1373,Z1373⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3763⟩,⟨⟨Z481,(R (R Z5382 u26 26) u90 90),Z481,Z481⟩,⟨Z1735,(R Z6980 u52 52),Z1735,Z1735⟩,Z2888,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5529 u29 29) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z2044,Z7418,Z2044,Z2044⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4788 u26 26) u90 90)⟩,⟨⟨Z976,Z5746,Z976,Z976⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7710 u52 52) u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5320 u26 26) u90 90),Z290,Z290⟩,⟨Z1393,(R (R Z6840 u28 28) u98 98),Z1393,Z1393⟩,Z2662,Z3823⟩,⟨⟨Z535,(R (R Z5398 u26 26) u90 90),Z535,Z535⟩,⟨Z1831,(R Z7043 u28 28),Z1831,Z1831⟩,(R u57 Z2940 57),(R Z4407 u29 29)⟩,⟨⟨(R Z780 u14 14),(R Z5582 u29 29),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u121 Z2119 121),(R Z7465 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318,(R Z4848 u100 100)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5777,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2405,(R Z7749 u28 28),Z2405,Z2405⟩,Z3609,(R (R Z5114 u29 29) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5170 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5791,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u103 Z2429 103),(R (R Z7757 u28 28) u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3620⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5325 u26 26) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6847 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2694,Z3828⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5404 u26 26) u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1893 u39 39),(R (R Z7129 u28 28) u98 98),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4511 u100 100)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5661 u100 100),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2128 121),(R Z7488 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328,Z4868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5208 u22 22) u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1191 32),Z5821,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R (R Z7817 u52 52) u98 98),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3672⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5354 u26 26) u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6890,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2761,Z3866⟩,⟨⟨(R u108 Z582 108),(R Z5423 u29 29),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1928,(R Z7248 u28 28),Z1928,Z1928⟩,(R u57 Z3034 57),Z4623⟩,⟨⟨Z864,(R Z5698 u100 100),Z864,Z864⟩,⟨(R u108 Z2219 108),(R Z7594 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3384,(R (R (R Z4925 u14 14) u22 22) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5251 u22 22) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),Z5852,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2550 121),Z3735⟩,⟨⟨(R u65 Z430 65),(R (R Z5371 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z6924 u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2850 u39 39),(R (R (R Z4189 u22 22) u26 26) u90 90)⟩,⟨⟨Z635,Z5471,Z635,Z635⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z7354 u28 28) u98 98),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u128 Z3102 128),(R (R Z4751 u22 22) u84 84)⟩,⟨⟨Z940,Z5721,Z940,Z940⟩,⟨(R u108 Z2281 108),(R Z7685 u52 52),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3443,(R (R Z5000 u14 14) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z5300 u22 22),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1378,(R Z6796 u28 28),Z1378,Z1378⟩,Z2642,Z3782⟩,⟨⟨(R Z491 u90 90),(R (R Z5387 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1787 u39 39),(R Z6996 u28 28),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5539 u29 29),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u103 Z2064 103),(R Z7432 u52 52),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u128 Z3247 128),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z2334,(R Z7735 u28 28),Z2334,Z2334⟩,Z3519,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5196 u22 22) u26 26) u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z5797,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u103 Z2441 103),(R (R Z7766 u28 28) u52 52),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3644⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5330 u26 26) u29 29) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1485,(R Z6860 u98 98),Z1485,Z1485⟩,(R (R Z2716 u84 84) u100 100),Z3832⟩,⟨⟨Z551,(R (R Z5408 u26 26) u90 90),Z551,Z551⟩,⟨(R u103 Z1899 103),(R Z7147 u98 98),(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u121 Z2961 121),Z4543⟩,⟨⟨(R u1 Z817 1),(R Z5672 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7520 u52 52),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341,Z4881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5223 u22 22) u29 29) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5830,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2507,Z7831,Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6894,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R (R Z2769 u118 118) u125 125),Z3881⟩,⟨⟨(R u108 Z587 108),(R Z5427 u29 29),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1947 u54 54),(R (R Z7255 u28 28) u52 52),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u121 Z3048 121),Z4647⟩,⟨⟨Z909,(R Z5704 u100 100),Z909,Z909⟩,⟨(R u108 Z2223 108),(R Z7607 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3390,(R (R (R Z4941 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5266 u22 22),Z141,Z141⟩,⟨(R Z1362 u28 28),Z6713,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3756⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5375 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1720,Z6929,Z1720,Z1720⟩,(R u103 Z2857 103),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5486,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z7360 u28 28) u52 52),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u128 (R u108 Z3114 108) 128),(R Z4767 u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5734,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z7692 u28 28),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3449,(R Z5037 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5311 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1385,(R Z6819 u28 28),Z1385,Z1385⟩,Z2649,Z3801⟩,⟨⟨Z514,(R (R Z5391 u26 26) u90 90),Z514,Z514⟩,⟨(R u103 Z1802 103),(R Z7011 u98 98),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u128 Z2913 128),Z4343⟩,⟨⟨(R u7 Z720 7),(R Z5567 u29 29),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),(R Z7446 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z4797 u26 26) u90 90)⟩,⟨⟨Z1056,Z5757,Z1056,Z1056⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7740 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3546,(R (R (R Z5085 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5803,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2463,(R Z7771 u98 98),Z2463,Z2463⟩,Z3651⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5334 u26 26) u29 29) u90 90),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6875,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2735,Z3854⟩,⟨⟨Z574,(R (R Z5412 u26 26) u90 90),Z574,Z574⟩,⟨Z1905,Z7185,Z1905,Z1905⟩,(R u57 Z3019 57),Z4579⟩,⟨⟨(R u65 Z845 65),(R Z5684 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7568 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3355,Z4899⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5227 u22 22) u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5836,Z1235,Z1235⟩,(R u57 Z2518 57),Z3708⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1659,(R Z6899 u52 52),Z1659,Z1659⟩,Z2827,Z3885⟩,⟨⟨(R u108 Z592 108),(R Z5451 u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1954,(R Z7267 u98 98),Z1954,Z1954⟩,(R u121 Z3058 121),Z4671⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5711,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2241,(R Z7643 u28 28),Z2241,Z2241⟩,Z3422,(R (R (R Z4945 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5279 u22 22),Z161,Z161⟩,⟨Z1368,Z6725,Z1368,Z1368⟩,Z2590,Z3760⟩,⟨⟨Z473,(R (R Z5379 u26 26) u90 90),Z473,Z473⟩,⟨Z1729,Z6965,Z1729,Z1729⟩,(R u103 Z2865 103),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z689,Z5502,Z689,Z689⟩,⟨Z2030,Z7383,Z2030,Z2030⟩,Z3211,(R (R Z4784 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5740,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2295,(R Z7705 u98 98),Z2295,Z2295⟩,Z3491,(R (R Z5066 u22 22) u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5317 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1390,Z6834,Z1390,Z1390⟩,Z2659,Z3808⟩,⟨⟨Z522,(R (R Z5395 u26 26) u90 90),Z522,Z522⟩,⟨Z1819,Z7026,Z1819,Z1819⟩,(R u128 Z2924 128),(R Z4383 u29 29)⟩,⟨⟨Z758,(R Z5576 u29 29),Z758,Z758⟩,⟨(R u121 Z2112 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 (R u126 Z3302 126) 128),(R Z4841 u100 100)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5772,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2401,(R (R Z7745 u28 28) u98 98),Z2401,Z2401⟩,Z3572,(R Z5094 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z5816,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2485 108),(R Z7809 u98 98),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3663⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5338 u26 26) u29 29) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1560 32),Z6886,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2744 u54 54) u61 61),Z3861⟩,⟨⟨Z578,(R (R Z5416 u26 26) u90 90),Z578,Z578⟩,⟨Z1914,(R Z7217 u28 28),Z1914,Z1914⟩,(R u57 Z3029 57),Z4599⟩,⟨⟨(R u65 Z853 65),(R Z5691 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2212 u44 44),(R (R Z7589 u28 28) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3373,(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5233 u22 22) u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1274 121),Z5848,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2542 121),Z3716⟩,⟨⟨(R u65 Z422 65),(R (R Z5366 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z6911,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2838,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5456,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7292 u52 52),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4733 u14 14) u84 84)⟩,⟨⟨Z919,Z5715,Z919,Z919⟩,⟨(R u108 Z2274 108),Z7654,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3428,(R (R (R Z4949 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R Z5292 u22 22),Z166,Z166⟩,⟨Z1374,(R Z6769 u28 28),Z1374,Z1374⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3775⟩,⟨⟨Z484,(R (R Z5383 u26 26) u90 90),Z484,Z484⟩,⟨Z1736,(R Z6992 u28 28),Z1736,Z1736⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5530 u29 29) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z2047,Z7422,Z2047,Z2047⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4789 u26 26) u90 90)⟩,⟨⟨Z982,Z5748,Z982,Z982⟩,⟨(R (R Z2318 u46 46) u61 61),Z7713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨Z291,(R (R Z5321 u26 26) u90 90),Z291,Z291⟩,⟨Z1430,(R Z6841 u28 28),Z1430,Z1430⟩,Z2663,Z3824⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5399 u26 26) u90 90),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7072 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2941 57),(R Z4411 u29 29)⟩,⟨⟨Z797,(R Z5586 u29 29),Z797,Z797⟩,⟨(R u121 Z2121 121),(R (R Z7466 u52 52) u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319,Z4849⟩,⟨⟨Z1103,Z5779,Z1103,Z1103⟩,⟨Z2407,(R (R Z7752 u28 28) u52 52),Z2407,Z2407⟩,Z3610,(R (R Z5132 u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26632 ok26632)
