import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s17420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044960) (lf 57349) (lf 57349)) (node (lf 11879702699) (lf 765688906628022284) (lf 11879702699) (lf 11879702699)) (lf 1892455) (lf 12214255627)) (node (node (lf 614411) (lf 7822320309438543102010) (lf 614411) (lf 614411)) (node (lf 4362575931) (lf 828753601236353050) (lf 4362575931) (lf 4362575931)) (lf 16175177905) (lf 1026930675532202056)) (node (node (lf 14295408787) (lf 8634103159368411021388) (lf 14295408787) (lf 14295408787)) (lf 4899528713) (lf 3522845) (lf 1117019159478976536)) (node (node (lf 15235080355) (lf 693629114103578632) (lf 15235080355) (lf 15235080355)) (lf 12544308438262509879316) (lf 3441003) (lf 105564659515436))) (node (node (node (lf 1597573) (lf 8855256905078282829868) (lf 1597573) (lf 1597573)) (node (lf 132503030833297) (lf 7231817312605183361044) (lf 132503030833297) (lf 132503030833297)) (lf 1925227) (lf 15436144742)) (node (node (lf 647185) (lf 7527172407557188288576) (lf 647185) (lf 647185)) (node (lf 106115288670369) (lf 828755800662294560) (lf 106115288670369) (lf 106115288670369)) (lf 8121147447) (lf 1117009265149542484)) (node (node (lf 85231410240267290920763402) (lf 9150621005030519259220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 128656485138570) (lf 3359035) (lf 131951865233436)) (node (node (lf 10847144907794593103878) (lf 936849886690279432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1810525) (lf 3539321) (lf 105565599039546))) (node (node (node (lf 1409392645) (lf 8633977040986658373676) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 7674728321559367811092) (lf 12550824099) (lf 12550824099)) (lf 7315742797) (lf 864791193073483830)) (node (node (lf 2214731785) (lf 8633995070778330677320) (lf 2214731785) (lf 2214731785)) (node (lf 55530505183301) (lf 936839987327451174) (lf 55530505183301) (lf 55530505183301)) (lf 3252619) (lf 1053967666459263076)) (node (node (lf 121506840682645) (lf 9150666053121420951658) (lf 121506840682645) (lf 121506840682645)) (lf 121510062301325) (lf 3293511) (lf 8855301932278463594524)) (node (node (lf 6862972516324592599178) (lf 6493920523659648335884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 193520556802080) (lf 1138712) (lf 136352327729216))) (node (node (node (lf 319495) (lf 9150449851752004452406) (lf 319495) (lf 319495)) (node (lf 12282380454) (lf 107756837699606) (lf 12282380454) (lf 12282380454)) (lf 15906676909) (lf 1026922978950807610)) (node (node (lf 7674638256168252833928) (lf 1080973869248675912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7822338331541218279556) (lf 7674755369545411149892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3293455) (lf 15435874328)) (node (node (lf 53330676293657) (lf 5903624711100845686792) (lf 53330676293657) (lf 53330676293657)) (lf 62128917192777) (lf 3440987) (lf 8486457122796149047324)) (node (node (lf 130303739125925) (lf 6493947545257412608012) (lf 130303739125925) (lf 130303739125925)) (lf 15772442819) (lf 10470121500) (lf 136353133035596)))) (node (node (node (node (lf 548869) (lf 131956697071716) (lf 548869) (lf 548869)) (node (lf 1433771) (lf 936849886958714892) (lf 1433771) (lf 1433771)) (lf 7584145509) (lf 12886040640)) (node (node (lf 1663115) (lf 8486403096093294919738) (lf 1663115) (lf 1663115)) (node (lf 4362575901) (lf 7453250302382673575962) (lf 4362575901) (lf 4362575901)) (lf 1007735) (lf 954875280517398604)) (node (node (lf 954848892909928580) (lf 8855473095452583051340) (lf 954848892909928580) (lf 954848892909928580)) (lf 5436416009) (lf 3178789) (lf 94568469331996)) (node (node (lf 1351717) (lf 828750301493461000) (lf 1351717) (lf 1351717)) (lf 14295802005) (lf 3457393) (lf 125355869110316))) (node (node (node (lf 1204363) (lf 8412553061706957799468) (lf 1204363) (lf 1204363)) (node (lf 1080961229026328720) (lf 6125039689778361270292) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13355992207901063921738) (lf 16107266160)) (node (node (lf 81605370723245044590002182) (lf 8633977051981774651456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115221553312) (lf 936849888300892192) (lf 106115221553312) (lf 106115221553312)) (lf 2039992) (lf 128652189450330)) (node (node (lf 837755303000948874) (lf 1080989262411497562) (lf 837755303000948874) (lf 837755303000948874)) (lf 42336231399437) (lf 3375425) (lf 7379472334386467536924)) (node (node (lf 1035923583015338118) (lf 882780298453483528) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6241869853) (lf 3391869) (lf 126456320278586))) (node (node (node (lf 10000343173) (lf 8855355984270085161004) (lf 10000343173) (lf 10000343173)) (node (lf 12013838485) (lf 765696601867108374) (lf 12013838485) (lf 12013838485)) (lf 7584194605) (lf 954863185889493046)) (node (node (lf 5436088337) (lf 8412670170690432434248) (lf 5436088337) (lf 5436088337)) (node (lf 125907571876035) (lf 909820588183765034) (lf 125907571876035) (lf 125907571876035)) (lf 3383707) (lf 1117019160485757030)) (node (node (lf 990879889489084556) (lf 936836691275677728) (lf 990879889489084556) (lf 990879889489084556)) (lf 8707800064226900869260) (lf 3490125) (lf 900805693421453340)) (node (node (lf 8633913991695749628042) (lf 666609715362562060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1859683) (lf 109960223064088) (lf 13422559304))) (node (node (node (lf 1122313) (lf 8486457137089800208438) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 936859778536783894) (lf 16711688377) (lf 16711688377)) (lf 16175161519) (lf 918839886428602432)) (node (node (lf 10403094675) (lf 8855464086054305038408) (lf 10403094675) (lf 10403094675)) (lf 8412670172896167501956) (lf 3227925) (lf 1116987273641295896)) (node (node (lf 105563922071696) (lf 7231790284410349322248) (lf 105563922071696) (lf 105563922071696)) (lf 101553901350691461298454544) (lf 3408225) (lf 1116978477548650524)) (node (node (lf 792728653582860428) (lf 693631313126834188) (lf 792728653582860428) (lf 792728653582860428)) (lf 6778806341) (lf 900805696441352220) (lf 126458065109076)))) (node (node (node (node (lf 286739) (lf 136354877866086) (lf 286739) (lf 286739)) (node (lf 11215908654132681342992) (lf 720657306387398676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7584145481) (lf 14228185172)) (node (node (lf 81000833945388945089052676) (lf 1053944574500356154) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11732417495893667069982) (lf 6125057710773940551712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 811091) (lf 1053954472319729740)) (node (node (lf 10256632915856606773254) (lf 116554675732564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 114362699776136) (lf 3260711) (lf 109961632350236)) (node (node (lf 125905692565667) (lf 7674566185375712411656) (lf 125905692565667) (lf 125905692565667)) (lf 2040021) (lf 3424627) (lf 102266795671606))) (node (node (node (lf 1597587) (lf 8412580083304722071596) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 720657308400746516) (lf 3959873587) (lf 3959873587)) (lf 15772442827) (lf 837764098019508268)) (node (node (lf 1433739) (lf 9150539929242110165056) (lf 1433739) (lf 1433739)) (node (lf 5033746499) (lf 936836688792567840) (lf 5033746499) (lf 5033746499)) (lf 893021) (lf 125353654517856)) (node (node (lf 18143888236557) (lf 1080989262411497568) (lf 18143888236557) (lf 18143888236557)) (lf 114912724082885) (lf 3522881) (lf 8412535038512355262492)) (node (node (lf 1400875) (lf 936823494653034504) (lf 1400875) (lf 1400875)) (lf 6241820749) (lf 3506557) (lf 112163071557696))) (node (node (node (lf 11074117765) (lf 8634112148975479734316) (lf 11074117765) (lf 11074117765)) (node (lf 11946721428) (lf 101165807435798) (lf 11946721428) (lf 11946721428)) (lf 16175177963) (lf 1026920779927552054)) (node (node (lf 11879456909) (lf 109957605965896) (lf 11879456909) (lf 11879456909)) (node (lf 125907840344261) (lf 96761721372720) (lf 125907840344261) (lf 125907840344261)) (lf 3260681) (lf 12482723864)) (node (node (lf 4228128799) (lf 630578716099051528) (lf 4228128799) (lf 4228128799)) (lf 5436465223) (lf 3342673) (lf 8633977032190565351452)) (node (node (lf 33538124898341) (lf 720652908340887564) (lf 33538124898341) (lf 33538124898341)) (lf 6913024035) (lf 9328869400) (lf 131954818023496))) (node (node (node (lf 9740205143287027277830) (lf 8634103147273783115830) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34638576050203) (lf 720660606935629850) (lf 34638576050203) (lf 34638576050203)) (lf 1925295) (lf 1116998270033264704)) (node (node (lf 1220629) (lf 954875277631717452) (lf 1220629) (lf 1220629)) (lf 12027736546106405347334) (lf 3227927) (lf 900822184887795736)) (node (node (lf 2617548835) (lf 747672307484508168) (lf 2617548835) (lf 2617548835)) (lf 131955422757064) (lf 3539297) (lf 1116978477548699676)) (node (node (lf 1062946280693858444) (lf 6272613637970259607564) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 130307497681061) (lf 85771235835932) (lf 786522)))) (node (node (node (node (lf 1106053) (lf 6863008545114027376684) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 5903651739295679725588) (lf 132503030849709) (lf 132503030849709)) (lf 8121000009) (lf 1106016)) (node (node (lf 112711552966797) (lf 8634112156672061128762) (lf 112711552966797) (lf 112711552966797)) (node (lf 1441187619047702576) (lf 828753601639006240) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 991349) (lf 116557561462868)) (node (node (lf 18143619751945) (lf 1035944469373648980) (lf 18143619751945) (lf 18143619751945)) (lf 129206375243971) (lf 3375405) (lf 10469769244)) (node (node (lf 15369281669) (lf 765686708141637640) (lf 15369281669) (lf 15369281669)) (lf 12765696388745191374922) (lf 3408249) (lf 125356540198966))) (node (node (node (lf 872488965) (lf 7822320301741961707564) (lf 872488965) (lf 872488965)) (node (lf 1466515) (lf 7674566191972782178324) (lf 1466515) (lf 1466515)) (lf 1062978719843958954) (lf 94567328858156)) (node (node (lf 1140957193) (lf 9150620994035402981440) (lf 1140957193) (lf 1140957193)) (node (lf 15235375299) (lf 936838887815823396) (lf 15235375299) (lf 15235375299)) (lf 1933532) (lf 136348502524000)) (node (node (lf 85837127663781805736280076) (lf 8855491123045232099428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 112713566560397) (lf 3162439) (lf 7379535384781250838556)) (node (node (lf 102815948431523) (lf 5903624713299868942348) (lf 102815948431523) (lf 102815948431523)) (lf 14832803997) (lf 9060483083) (lf 125357211287616))) (node (node (node (lf 13221798021) (lf 9150666019036560490540) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 91264163037206) (lf 101717107957927) (lf 101717107957927)) (lf 16175177957) (lf 918836587893719098)) (node (node (lf 14026940553) (lf 1117002666804461640) (lf 14026940553) (lf 14026940553)) (node (lf 117111747289221) (lf 114361557975110) (lf 117111747289221) (lf 117111747289221)) (lf 3244301) (lf 14227767320)) (node (node (lf 1318945) (lf 630578719320277000) (lf 1318945) (lf 1318945)) (lf 62127843434569) (lf 3473749) (lf 918820092333621276)) (node (node (lf 90673421238059478307651620) (lf 5903651734897633214476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15369789603) (lf 126452897726488) (lf 125358016593996))) (node (node (node (lf 109960827576454) (lf 8412580091001303466042) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550815914) (lf 7674566195271317061658) (lf 12550815914) (lf 12550815914)) (lf 7584194641) (lf 109960491647048)) (node (node (lf 46731190509573) (lf 1080976068271882316) (lf 46731190509573) (lf 46731190509573)) (lf 4899528773) (lf 3490073) (lf 1026930672914726936)) (node (node (lf 12013838499) (lf 882780298318888968) (lf 12013838499) (lf 12013838499)) (lf 131955422724240) (lf 3178857) (lf 9150638988642703196188)) (node (node (lf 4228259887) (lf 7453205258689818394636) (lf 4228259887) (lf 4228259887)) (lf 129757741858980) (lf 1035913685262712860) (lf 16643981402))))) (node (node (node (node (node (lf 90117) (lf 16643981408) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 7453250294686092181516) (lf 11879702695) (lf 11879702695)) (lf 6912794663) (lf 12214951990)) (node (node (lf 1155211) (lf 900822186095870010) (lf 1155211) (lf 1155211)) (node (lf 4094124077) (lf 6494019610548032061466) (lf 4094124077) (lf 4094124077)) (lf 16174948529) (lf 1035937874518523976)) (node (node (lf 10537312389) (lf 8855464088253328293964) (lf 10537312389) (lf 10537312389)) (lf 5436416069) (lf 3178785) (lf 1080992560946429976)) (node (node (lf 12013887651) (lf 6125039683181291503624) (lf 12013887651) (lf 12013887651)) (lf 12544308438262509764628) (lf 3457387) (lf 109962706092076))) (node (node (node (lf 1138823) (lf 9150404810258172526636) (lf 1138823) (lf 1138823)) (node (lf 132504104607889) (lf 693635711173345300) (lf 132504104607889) (lf 132504104607889)) (lf 59930565173323) (lf 15436177510)) (node (node (lf 385055) (lf 7822320312737077985344) (lf 385055) (lf 385055)) (node (lf 12953518256) (lf 7453250305681208459296) (lf 12953518256) (lf 12953518256)) (lf 7986798647) (lf 9328918618)) (node (node (lf 102814874558611) (lf 8855491114249139077204) (lf 102814874558611) (lf 102814874558611)) (lf 1679437) (lf 3522875) (lf 136349911810076)) (node (node (lf 10847144912192639614982) (lf 882780298319216648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6510321755) (lf 3187075) (lf 109963645616186))) (node (node (node (lf 4630683653) (lf 8855337969871575646252) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 936830091722801172) (lf 12550824083) (lf 12550824083)) (lf 7315742765) (lf 900819990092513334)) (node (node (lf 3288473609) (lf 8855355999663247949896) (lf 3288473609) (lf 3288473609)) (node (lf 55531042054213) (lf 792726997066711082) (lf 55531042054213) (lf 55531042054213)) (lf 3318163) (lf 1080989264223535204)) (node (node (lf 121506572181645) (lf 720657312494387220) (lf 121506572181645) (lf 121506572181645)) (lf 130306155323533) (lf 3342663) (lf 9150449837458353291292)) (node (node (lf 8633859947400709554314) (lf 828743704692031500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1585320401323032608) (lf 94567328481304) (lf 112163608428616))) (node (node (node (lf 581639) (lf 900819987475267638) (lf 581639) (lf 581639)) (node (lf 12953526455) (lf 909834881834975254) (lf 12953526455) (lf 12953526455)) (lf 15906480301) (lf 1053944576715079738)) (node (node (lf 1204243) (lf 1117002666804510792) (lf 1204243) (lf 1204243)) (lf 8412634141899923931268) (lf 3326223) (lf 15704342552)) (node (node (lf 87045020344130017658339344) (lf 6124985639985762959368) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 53331750363153) (lf 3490139) (lf 8855392004271011168284)) (node (node (lf 97318390243469) (lf 828747003226963980) (lf 97318390243469) (lf 97318390243469)) (lf 15772442787) (lf 774704907143184412) (lf 14227816532)))) (node (node (node (node (lf 155659) (lf 136354743648356) (lf 155659) (lf 155659)) (node (lf 1433767) (lf 882782497476739084) (lf 1433767) (lf 1433767)) (lf 8121016421) (lf 13422878792)) (node (node (lf 1155085) (lf 8633977048683239768122) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 7674611231267590848538) (lf 4094009373) (lf 4094009373)) (lf 974947) (lf 112159514902604)) (node (node (lf 84022336846697872777953286) (lf 8855491109851092566092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14027399365) (lf 3195173) (lf 100066027552796)) (node (node (lf 1315075282931302404) (lf 720650711330979848) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 121510330671253) (lf 3482023) (lf 126455380754476))) (node (node (node (lf 1335435) (lf 8486340038001930223660) (lf 1335435) (lf 1335435)) (node (lf 8855301943827497320592) (lf 6272613642368306118676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13355992207901063921706) (lf 16644104312)) (node (node (lf 1187979) (lf 8855337980866691924032) (lf 1187979) (lf 1187979)) (node (lf 4765294659) (lf 87965628350496) (lf 4765294659) (lf 4765294659)) (lf 1007723) (lf 136348502523994)) (node (node (lf 102264984453258) (lf 1117018059967332442) (lf 102264984453258) (lf 102264984453258)) (lf 44535388872717) (lf 3408193) (lf 8412490002516081475612)) (node (node (lf 1035927981061849222) (lf 7453367386077380771848) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510321749) (lf 3416479) (lf 131953878499386))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 12416491669) (lf 101165404733462) (lf 12416491669) (lf 12416491669)) (lf 7315693645) (lf 100064886997046)) (node (node (lf 5436219409) (lf 8486457146985404858440) (lf 5436219409) (lf 5436219409)) (node (lf 117111747289283) (lf 7453367404769078444074) (lf 117111747289283) (lf 117111747289283)) (lf 3178761) (lf 10469212184)) (node (node (lf 990878240020267148) (lf 936836691678330912) (lf 990878240020267148) (lf 990878240020267148)) (lf 8707854109071898132620) (lf 3178833) (lf 900805693824106524)) (node (node (lf 1417261) (lf 7453151215494289850380) (lf 1417261) (lf 1417261)) (lf 6913040483) (lf 112159246352408) (lf 125357748158536))) (node (node (node (lf 9739988966106397196292) (lf 8855392018564662329398) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136352328261814) (lf 6125039693076896153626) (lf 136352328261814) (lf 136352328261814)) (lf 1974503) (lf 954868683447631936)) (node (node (lf 12013707411) (lf 8634112164368642523208) (lf 12013707411) (lf 12013707411)) (lf 12027628456416746422278) (lf 3277077) (lf 900819985864507416)) (node (node (lf 10805805200) (lf 666607516339306504) (lf 10805805200) (lf 10805805200)) (lf 132505178579145) (lf 3440993) (lf 1026906483659112476)) (node (node (lf 1062946280693907620) (lf 7453178237092054122508) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7315693637) (lf 900805696709787676) (lf 128657088397396)))) (node (node (node (node (lf 548883) (lf 131957099724906) (lf 548883) (lf 548883)) (node (lf 11216124826914795126800) (lf 792714901499068436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8121016393) (lf 14228217940)) (node (node (lf 95118293082253) (lf 1116994970223067194) (lf 95118293082253) (lf 95118293082253)) (node (lf 11732412989545260630046) (lf 738678304516898848) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 111830139851395718072385586) (lf 1117004867103031372)) (node (node (lf 18143619768341) (lf 1080980466318393428) (lf 18143619768341) (lf 18143619768341)) (lf 1663051) (lf 3309863) (lf 112160655638556)) (node (node (lf 15369281699) (lf 828753600028393480) (lf 15369281699) (lf 15369281699)) (lf 2040009) (lf 3506547) (lf 105565330604086))) (node (node (node (lf 1597603) (lf 8486367059599694495788) (lf 1597603) (lf 1597603)) (node (lf 1499315) (lf 7231844334202947633172) (lf 1499315) (lf 1499315)) (lf 15772442795) (lf 900814492802809900)) (node (node (lf 1433735) (lf 1116998268757950528) (lf 1433735) (lf 1433735)) (node (lf 5570617411) (lf 7674755349754201849888) (lf 5570617411) (lf 5570617411)) (lf 761917) (lf 126452897726560)) (node (node (lf 15944730714125) (lf 1117018059967332448) (lf 15944730714125) (lf 15944730714125)) (lf 114912724082829) (lf 3547567) (lf 8855256896282189807644)) (node (node (lf 58827831877675) (lf 7674755336560062316552) (lf 58827831877675) (lf 58827831877675)) (lf 6241820701) (lf 3539325) (lf 116561118134336))) (node (node (node (lf 13221601413) (lf 8855473077860397006892) (lf 13221601413) (lf 13221601413)) (node (lf 12349374612) (lf 882793492458504214) (lf 12349374612) (lf 12349374612)) (lf 15906726117) (lf 1053942377691824182)) (node (node (lf 14026940557) (lf 1026930672914874440) (lf 14026940557) (lf 14026940557)) (node (lf 125908377215173) (lf 936845484885590064) (lf 125908377215173) (lf 125908377215173)) (lf 3293449) (lf 12885426200)) (node (node (lf 2080595991) (lf 5682227753418909384712) (lf 2080595991) (lf 2080595991)) (lf 5302214727) (lf 3375445) (lf 8855337961075482624028)) (node (node (lf 24741897609229) (lf 882782497342144524) (lf 24741897609229) (lf 24741897609229)) (lf 15504023779) (lf 9328918552) (lf 136352864600136))) (node (node (node (lf 79174032212100) (lf 8855491097756464660534) (lf 79174032212100) (lf 79174032212100)) (node (lf 94905178124558541550665770) (lf 7231844337501482516506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892527) (lf 918844284475113544)) (node (node (lf 46731190509587) (lf 8855392030659290234956) (lf 46731190509587) (lf 46731190509587)) (lf 12027736546106338197510) (lf 3277079) (lf 1116994970222805016)) (node (node (lf 2886000675) (lf 792708304429301768) (lf 2886000675) (lf 2886000675)) (lf 114912656949392) (lf 3375461) (lf 8634103132980131954716)) (node (node (lf 1433647) (lf 720652910354235404) (lf 1433647) (lf 1433647)) (lf 125909316706469) (lf 85770967449628) (lf 15301640282)))) (node (node (node (node (lf 1138821) (lf 7084369473998944649260) (lf 1138821) (lf 1138821)) (node (lf 132504104607919) (lf 6125012668180596998164) (lf 132504104607919) (lf 132504104607919)) (lf 8121098313) (lf 1138784)) (node (node (lf 6346382602072256233604) (lf 8855491099955487916090) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1441187619047702560) (lf 7231871362397781671968) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 958565) (lf 1035944471588290644)) (node (node (lf 1261025489527668744) (lf 1080980466318442580) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 112163810721930) (lf 3178801) (lf 125354795368476)) (node (node (lf 1026915284114751620) (lf 792708305905909768) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12765696388745191374874) (lf 3424633) (lf 126456051843126))) (node (node (node (lf 1409359877) (lf 900814489514475564) (lf 1409359877) (lf 1409359877)) (node (lf 12550856883) (lf 936849887495585812) (lf 12550856883) (lf 12550856883)) (lf 1941613) (lf 94567328907308)) (node (node (lf 2214731789) (lf 9150666030031676768320) (lf 2214731789) (lf 2214731789)) (node (lf 124258371535043) (lf 7453250308979743342630) (lf 124258371535043) (lf 124258371535043)) (lf 3162371) (lf 136348770959456)) (node (node (lf 85837127663780156267462668) (lf 9150639028225121796196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 121510062301381) (lf 3211591) (lf 8855274910680699322396)) (node (node (lf 129204227498147) (lf 6051198665889813790732) (lf 129204227498147) (lf 129204227498147)) (lf 14832738461) (lf 85770966892568) (lf 126456722931776))) (node (node (node (lf 1105927) (lf 7084387493895012302902) (lf 1105927) (lf 1105927)) (node (lf 101167352135846) (lf 909820588183601174) (lf 101167352135846) (lf 101167352135846)) (lf 16175177933) (lf 954865384912748602)) (node (node (lf 11879587985) (lf 1026930672914923592) (lf 11879587985) (lf 11879587985)) (node (lf 125907840311429) (lf 107756837699646) (lf 125907840311429) (lf 125907840311429)) (lf 3162383) (lf 737304)) (node (node (lf 35736342732825) (lf 7453115184498247565320) (lf 35736342732825) (lf 35736342732825)) (lf 53331750395977) (lf 3490133) (lf 954848888949997596)) (node (node (lf 97318390292645) (lf 6051225687487578062860) (lf 97318390292645) (lf 97318390292645)) (lf 15772475619) (lf 128652189450264) (lf 126457528238156))) (node (node (node (lf 106507) (lf 8486367067296275890234) (lf 106507) (lf 106507)) (node (lf 12550815898) (lf 6272631660065350516762) (lf 12550815898) (lf 12550815898)) (lf 7584194609) (lf 109960223260744)) (node (node (lf 10182728842672787832836) (lf 1117004865827717196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 40136939708425) (lf 3162395) (lf 1080973869248479256)) (node (node (lf 15235063971) (lf 74771488489480) (lf 15235063971) (lf 15235063971)) (lf 6107603027) (lf 3309929) (lf 9150666010240467468316)) (node (node (lf 3154468903) (lf 7674566187574735667212) (lf 3154468903) (lf 3154468903)) (lf 125909249589412) (lf 1053928084040663068) (lf 15301640288))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (node (lf 1450159) (lf 792710504392294412) (lf 1450159) (lf 1450159)) (lf 15504007335) (lf 12483387450)) (node (node (lf 1269899) (lf 900822186498523194) (lf 1269899) (lf 1269899)) (node (lf 4094124061) (lf 828755800259641370) (lf 4094124061) (lf 4094124061)) (lf 132507057660081) (lf 1053952273296474184)) (node (node (lf 14295474325) (lf 9150611993433217990732) (lf 14295474325) (lf 14295474325)) (lf 44535120437257) (lf 3211553) (lf 1117021358502264856)) (node (node (lf 15235113123) (lf 6272613635771236352008) (lf 15235113123) (lf 15235113123)) (lf 14832804037) (lf 3285391) (lf 112161729380396))) (node (node (node (lf 1204359) (lf 7084387488397454164012) (lf 1204359) (lf 1204359)) (node (lf 864788446912544912) (lf 7453178241490100633620) (lf 864788446912544912) (lf 864788446912544912)) (lf 59930565173291) (lf 15704612970)) (node (node (lf 647199) (lf 900825484630753344) (lf 647199) (lf 647199)) (node (lf 12953518240) (lf 882806692772347936) (lf 12953518240) (lf 12953518240)) (lf 2039929) (lf 125353654517850)) (node (node (lf 85772310036618) (lf 9150666041026793046100) (lf 85772310036618) (lf 85772310036618)) (lf 44535388921925) (lf 3309887) (lf 6862963500321660567580)) (node (node (lf 10847144912193109417990) (lf 74771488817160) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 6241869909) (lf 3219847) (lf 116560715481146))) (node (node (node (lf 4630814725) (lf 8412634126500250615852) (lf 4630814725) (lf 4630814725)) (node (lf 12416606373) (lf 7674755343157132083220) (lf 12416606373) (lf 12416606373)) (lf 7584194661) (lf 918834388870463542)) (node (node (lf 5435957257) (lf 954873078205808712) (lf 5435957257) (lf 5435957257)) (node (lf 55531042086981) (lf 909828291207708714) (lf 55531042086981) (lf 55531042086981)) (lf 3482023) (lf 1117018061242564708)) (node (node (lf 720662262378037388) (lf 101165808132128) (lf 720662262378037388) (lf 720662262378037388)) (lf 8707854109071898132676) (lf 3195211) (lf 7527172387765978988572)) (node (node (lf 8633913991695816810634) (lf 666609714825691148) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 193520556703776) (lf 100064886702104) (lf 116561655005256))) (node (node (node (lf 1122439) (lf 8412616117599299239990) (lf 1122439) (lf 1122439)) (node (lf 16711622839) (lf 936856480001851414) (lf 16711622839) (lf 16711622839)) (lf 16175161575) (lf 1116994971498381370)) (node (node (lf 1543675923) (lf 8486529204579442917448) (lf 1543675923) (lf 1543675923)) (lf 8412670170696942895236) (lf 3178773) (lf 16107044888)) (node (node (lf 87046200935750735069642768) (lf 6493920521460625080328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 101553901350691461298487368) (lf 3318163) (lf 9150539909450900865052)) (node (node (lf 130304007577765) (lf 693631312589963276) (lf 130304007577765) (lf 130304007577765)) (lf 8634112179769926238370) (lf 819740903416971292) (lf 14227865684)))) (node (node (node (node (lf 286731) (lf 128658296356966) (lf 286731) (lf 286731)) (node (lf 1450033) (lf 936825693676290060) (lf 1450033) (lf 1450033)) (lf 6913040457) (lf 13422911560)) (node (node (lf 42334217805837) (lf 9150485882748046737466) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244535) (lf 936849887898239002) (lf 35738356244535) (lf 35738356244535)) (lf 974931) (lf 112159514951756)) (node (node (lf 10256524826167014998022) (lf 9150639015030982262860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 13490495625) (lf 3162407) (lf 102265050841116)) (node (node (lf 1315106069256880132) (lf 7231844327605877866504) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 120960574849172) (lf 3359091) (lf 131952938975276))) (node (node (node (lf 1597579) (lf 9150422824656682041388) (lf 1597579) (lf 1597579)) (node (lf 1080969475564880016) (lf 6493974571253223391252) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 13355992207901063725098) (lf 16644137080)) (node (node (lf 1187975) (lf 9150485886046581620800) (lf 1187975) (lf 1187975)) (node (lf 5033730115) (lf 882793492593016864) (lf 5033730115) (lf 5033730115)) (lf 1007707) (lf 136348770959450)) (node (node (lf 1286173) (lf 1117019159478976602) (lf 1286173) (lf 1286173)) (lf 100344827939109294114947140) (lf 3440961) (lf 8633850931400998748188)) (node (node (lf 1035927981531652230) (lf 7674728314962298044424) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510321741) (lf 3441021) (lf 136351925076026))) (node (node (node (lf 13221568645) (lf 8634103141776224976940) (lf 13221568645) (lf 13221568645)) (node (lf 12349489316) (lf 747685501624123414) (lf 12349489316) (lf 12349489316)) (lf 7315693613) (lf 100064618610742)) (node (node (lf 9731940489) (lf 8634031099575349706824) (lf 9731940489) (lf 9731940489)) (node (lf 125907840311491) (lf 936842186350706730) (lf 125907840311491) (lf 125907840311491)) (lf 3211529) (lf 11543085080)) (node (node (lf 990879889489035404) (lf 96764875489328) (lf 990879889489035404) (lf 990879889489035404)) (lf 8707854107422429315212) (lf 3244369) (lf 8412616103305648078876)) (node (node (lf 26941055131685) (lf 7674512144379207122956) (lf 26941055131685) (lf 26941055131685)) (lf 7181475939) (lf 112159514787864) (lf 126457259802696))) (node (node (node (lf 79791760533807327459983364) (lf 1080963973644025910) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1531963) (lf 6272613645666841002010) (lf 1531963) (lf 1531963)) (lf 1974447) (lf 105562445135936)) (node (node (lf 12013756563) (lf 8855491107652069310536) (lf 12013756563) (lf 12013756563)) (lf 98531217785703672605851654) (lf 3162391) (lf 1080963973643681816)) (node (node (lf 12886220956) (lf 7674512142180183867400) (lf 12886220956) (lf 12886220956)) (lf 132505178579089) (lf 3490145) (lf 1035913683048071196)) (node (node (lf 1062946280693907596) (lf 7674539165976971395084) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6778560549) (lf 918820095219302428) (lf 131955623329876)))) (node (node (node (node (lf 548899) (lf 136355146301546) (lf 548899) (lf 548899)) (node (lf 11216124835161333678096) (lf 101165002047508) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 8121098341) (lf 1106010)) (node (node (lf 112710479126669) (lf 8634103149472806371386) (lf 112710479126669) (lf 112710479126669)) (node (lf 1581121) (lf 7674584212968361459744) (lf 1581121) (lf 1581121)) (lf 1859763) (lf 116557292978260)) (node (node (lf 13745439023113) (lf 1117009263874228308) (lf 13745439023113) (lf 13745439023113)) (lf 58829979623499) (lf 3195179) (lf 116558702215196)) (node (node (lf 11611185285) (lf 747672309632122888) (lf 11611185285) (lf 11611185285)) (lf 16711852233) (lf 3539315) (lf 109963377180726))) (node (node (node (lf 7158066364012550996100) (lf 9150449846254446313516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532083) (lf 720657308937617428) (lf 1532083) (lf 1532083)) (lf 15772246187) (lf 918828891312324652)) (node (node (lf 95667176423558) (lf 1116998268757999680) (lf 95667176423558) (lf 95667176423558)) (node (lf 13624713411) (lf 765702100767555620) (lf 13624713411) (lf 13624713411)) (lf 14020074998952721350716) (lf 126453166162016)) (node (node (lf 18143888187405) (lf 1117019159478976608) (lf 18143888187405) (lf 18143888187405)) (lf 121509793849541) (lf 3178821) (lf 9150404801462079504412)) (node (node (lf 90067113590792198824411146) (lf 666609712141336588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6241755165) (lf 3383707) (lf 12885639232))) (node (node (node (lf 11074183301) (lf 8855491092258906521644) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 87965628104726) (lf 1499191) (lf 1499191)) (lf 15906726093) (lf 864793392365174842)) (node (node (lf 10805715081) (lf 1035937872303833160) (lf 10805715081) (lf 10805715081)) (node (lf 125907571875973) (lf 114361557975102) (lf 125907571875973) (lf 125907571875973)) (lf 3326217) (lf 13422362648)) (node (node (lf 4228112411) (lf 5903588682303826657288) (lf 4228112411) (lf 4228112411)) (lf 1712209) (lf 3391829) (lf 9150485866255372320796)) (node (node (lf 59926403964941) (lf 909804095509020684) (lf 59926403964941) (lf 59926403964941)) (lf 15772459235) (lf 125353386082328) (lf 116561923440716))) (node (node (node (lf 900799099506311300) (lf 9150666024534118629430) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 94905178124558541550665754) (lf 720660607472500762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131957100691630) (lf 954873081225707592)) (node (node (lf 46731190542357) (lf 9150539935839179931724) (lf 46731190542357) (lf 46731190542357)) (lf 1646665) (lf 3293463) (lf 1116998268757737496)) (node (node (lf 11208532131) (lf 101164196741128) (lf 11208532131) (lf 11208532131)) (lf 1080978823225868432) (lf 3424613) (lf 9150620974244193681436)) (node (node (lf 3288719403) (lf 7231844329804901122060) (lf 3288719403) (lf 3288719403)) (lf 130307497435301) (lf 85771235885084) (lf 15435874394)))) (node (node (node (node (lf 1204357) (lf 8412535047308448284716) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 6272586620770541846548) (lf 106114751766673) (lf 106114751766673)) (lf 1621357445350457416) (lf 15301927012)) (node (node (lf 7526974222789667537028) (lf 9150639005135377612858) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11806208975238779502624) (lf 747685503771656224) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 958549) (lf 1053958870366240852)) (node (node (lf 1269787) (lf 1117009263874277460) (lf 1269787) (lf 1269787)) (lf 128656552321162) (lf 3244337) (lf 126454307012636)) (node (node (lf 1368103) (lf 882806691161735176) (lf 1368103) (lf 1368103)) (lf 12765696388745191309338) (lf 3449251) (lf 131953610063926))) (node (node (node (lf 2483101701) (lf 8412616112101741101100) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 882786895523250196) (lf 12282388643) (lf 12282388643)) (lf 7584194667) (lf 1026915282369413164)) (node (node (lf 3288473613) (lf 7822338331533634011208) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 936849888703545382) (lf 1613893) (lf 1613893)) (lf 3187075) (lf 1035953267681312868)) (node (node (lf 88521223397525) (lf 9150666049822886068324) (lf 88521223397525) (lf 88521223397525)) (lf 130306155323589) (lf 3227975) (lf 9150422815860589019164)) (node (node (lf 129205167038635) (lf 6124985642184786214924) (lf 129205167038635) (lf 129205167038635)) (lf 121510263619740) (lf 85771235328024) (lf 128655746220096))) (node (node (node (lf 73735) (lf 7379535399074901999670) (lf 73735) (lf 73735)) (node (lf 12349530290) (lf 107764488110102) (lf 12349530290) (lf 12349530290)) (lf 16175177901) (lf 102263910252602)) (node (node (lf 14027071633) (lf 1035937872303882312) (lf 14027071633) (lf 14027071633)) (node (lf 125908377182341) (lf 114354578571326) (lf 125908377182341) (lf 125908377182341)) (lf 3244303) (lf 786456)) (node (node (lf 53328528777241) (lf 7674476113383164837896) (lf 53328528777241) (lf 53328528777241)) (lf 62127843418185) (lf 3539285) (lf 954848889352650780)) (node (node (lf 97318390292621) (lf 6125012663782550487052) (lf 97318390292621) (lf 97318390292621)) (lf 15504007363) (lf 136348502523928) (lf 128656551526476))) (node (node (node (lf 221195) (lf 8855301948771138011194) (lf 221195) (lf 221195)) (node (lf 12550750362) (lf 6493992588950267789338) (lf 12550750362) (lf 12550750362)) (lf 7583965233) (lf 1026930672914726919)) (node (node (lf 83418980732527781374738436) (lf 1080976068271931468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5436416071) (lf 3440925) (lf 1117002666804314136)) (node (node (lf 11476983971) (lf 936823494652641288) (lf 11476983971) (lf 11476983971)) (lf 1744981) (lf 3342697) (lf 100067101294636)) (node (node (lf 4228243499) (lf 738667308863750156) (lf 4228243499) (lf 4228243499)) (lf 1062975421309026468) (lf 11543863340) (lf 15435874400))))) (node (node (node (node (node (lf 286725) (lf 128658162139236) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 909828289194442764) (lf 11745452199) (lf 11745452199)) (lf 15503999142) (lf 12886007872)) (node (node (lf 1400971) (lf 8412616119798322495546) (lf 1400971) (lf 1400971)) (node (lf 4362575917) (lf 765696603209416730) (lf 4362575917) (lf 4362575917)) (lf 132506990543024) (lf 1117002667811340360)) (node (node (lf 14295408773) (lf 8634112166567665778764) (lf 14295408773) (lf 14295408773)) (lf 4899512329) (lf 3244321) (lf 1117024657037197336)) (node (node (lf 8338730055520019054755) (lf 6493974564656153624584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832803989) (lf 3408241) (lf 116559775957036))) (node (node (node (lf 1597575) (lf 7379535393577343860780) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880044) (lf 7674539170375017906196) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 59930564976683) (lf 16107233392)) (node (node (lf 647215) (lf 8412616123096857378880) (lf 647215) (lf 647215)) (node (lf 12953452704) (lf 909828290536620064) (lf 12953452704) (lf 12953452704)) (lf 206716307161204) (lf 126453166162010)) (node (node (lf 102265051635850) (lf 136347495694426) (lf 102265051635850) (lf 102265051635850)) (lf 44535388921869) (lf 3350935) (lf 7084324429206577840156)) (node (node (lf 819750800901554310) (lf 936823494652968968) (lf 819750800901554310) (lf 819750800901554310)) (lf 6241869901) (lf 3375485) (lf 125356808634426))) (node (node (node (lf 9463472261) (lf 8633995055385167888428) (lf 9463472261) (lf 9463472261)) (node (lf 12416606357) (lf 720660604922314774) (lf 12416606357) (lf 12416606357)) (lf 7584194637) (lf 954863185621057590)) (node (node (lf 3288604689) (lf 954873078608461896) (lf 3288604689) (lf 3288604689)) (node (lf 97926681079912863791333380) (lf 936849888971980842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3514795) (lf 1080990363466727526)) (node (node (lf 990879889489084564) (lf 87969185185824) (lf 990879889489084564) (lf 990879889489084564)) (lf 8117504253868195217548) (lf 3457357) (lf 7822320292945868685340)) (node (node (lf 8633913990596238000266) (lf 7231790286609372577804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1585320401323032608) (lf 102263909990424) (lf 13422510152))) (node (node (node (lf 1368199) (lf 8486403093894271664182) (lf 1368199) (lf 1368199)) (node (lf 136902151184567) (lf 114354578571286) (lf 136902151184567) (lf 136902151184567)) (lf 1974507) (lf 900825487650652224)) (node (node (lf 1812127763) (lf 8634103157169387765832) (lf 1812127763) (lf 1812127763)) (lf 8412670172895966150788) (lf 3195157) (lf 16643981336)) (node (node (lf 106113677893777) (lf 828743704423596040) (lf 106113677893777) (lf 106113677893777)) (lf 101553901283135817486237712) (lf 3375457) (lf 85768350154780)) (node (node (lf 130304007577741) (lf 7231817308207136849932) (lf 130304007577741) (lf 130304007577741)) (lf 1876069) (lf 837755301926486044) (lf 125358553464916)))) (node (node (node (node (lf 548875) (lf 131956831289446) (lf 548875) (lf 548875)) (node (lf 62126769446957) (lf 693635708220522516) (lf 62126769446957) (lf 62126769446957)) (lf 8121098343) (lf 13691347020)) (node (node (lf 80999653353768227677749252) (lf 9150503897146556252218) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96111964126363120197550110) (lf 936833390257684506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1007699) (lf 1026932874555457612)) (node (node (lf 10256632915856673923078) (lf 9150666036628746534988) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 14027399305) (lf 3227943) (lf 105563585773596)) (node (node (lf 11611185315) (lf 720650711867850760) (lf 11611185315) (lf 11611185315)) (lf 1745097) (lf 3391859) (lf 136350985551916))) (node (node (node (lf 1335443) (lf 7379562415175108132908) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863632) (lf 828750302298767380) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 109412288167125515646877738) (lf 819749699509993516)) (node (node (lf 1433745) (lf 9150503900445091135552) (lf 1433745) (lf 1433745)) (node (lf 6644342851) (lf 7674728328156437577760) (lf 6644342851) (lf 6644342851)) (lf 1007675) (lf 125353386082400)) (node (node (lf 18143888236565) (lf 1117024657037197402) (lf 18143888236565) (lf 18143888236565)) (lf 100344827939107644646129676) (lf 3506497) (lf 7379517370382741323804)) (node (node (lf 8486322024707295297670) (lf 909801896486158344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510321693) (lf 3473789) (lf 109964048269376))) (node (node (node (lf 10000375941) (lf 8855464070661142249516) (lf 10000375941) (lf 10000375941)) (node (lf 12349489300) (lf 792721498568917014) (lf 12349489300) (lf 12349489300)) (lf 7315497005) (lf 100064887046198)) (node (node (lf 10805715085) (lf 9150539933640156676168) (lf 10805715085) (lf 10805715085)) (node (lf 125908377182403) (lf 936849889374634032) (lf 125908377182403) (lf 125908377182403)) (lf 3227913) (lf 12214255640)) (node (node (lf 2214846487) (lf 5460866824533992112136) (lf 2214846487) (lf 2214846487)) (lf 8707854109071898083468) (lf 3293521) (lf 8486403079600620503068)) (node (node (lf 26941055131661) (lf 693631310174011404) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 116557561364504) (lf 128656283091016))) (node (node (node (lf 9740205138888510980100) (lf 8486529194683838267446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33539064422427) (lf 828750302701420570) (lf 33539064422427) (lf 33539064422427)) (lf 1925351) (lf 1026926277485690944)) (node (node (lf 97866870849683) (lf 954875277229064268) (lf 97866870849683) (lf 97866870849683)) (lf 12027736542807803314182) (lf 3211543) (lf 1116992771199516696)) (node (node (lf 12886220944) (lf 720650709317632008) (lf 12886220944) (lf 12886220944)) (lf 132505178546321) (lf 3514795) (lf 1080949679992864796)) (node (node (lf 1062944631225090188) (lf 6125039685380314759180) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 107598678076771388835266596) (lf 954848892238331932) (lf 136353669906516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355548954736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783085) (lf 936830091722407956) (lf 106114751783085) (lf 106114751783085)) (lf 7584129097) (lf 1138778)) (node (node (lf 112711552868493) (lf 8855464078357723643962) (lf 112711552868493) (lf 112711552868493)) (node (lf 35738356162593) (lf 6494001599448057430048) (lf 35738356162593) (lf 35738356162593)) (lf 1851570) (lf 116557561413716)) (node (node (lf 18143619768329) (lf 1026937269984690260) (lf 18143619768329) (lf 18143619768329)) (lf 99740291179273090748661770) (lf 3244331) (lf 10469720092)) (node (node (lf 15369347237) (lf 7674593206973476683784) (lf 15369347237) (lf 15369347237)) (lf 16644735176) (lf 3252619) (lf 112162400469046))) (node (node (node (lf 1089541) (lf 7527172396562072010796) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7453205263087864905748) (lf 1466531) (lf 1466531)) (lf 129207851638955) (lf 954857688331354156)) (node (node (lf 1187857) (lf 9150611986836148224064) (lf 1187857) (lf 1187857)) (node (lf 15235326147) (lf 792723698531827748) (lf 15235326147) (lf 15235326147)) (lf 1941725) (lf 128652189450336)) (node (node (lf 85837127663781805736280084) (lf 1117024657037197408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 130305886871749) (lf 3195205) (lf 7084387479601361141788)) (node (node (lf 102816082665643) (lf 5682263784414951669772) (lf 102816082665643) (lf 102816082665643)) (lf 14832804045) (lf 1105931) (lf 12885688384))) (node (node (node (lf 13221666949) (lf 9150638997438796218412) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 101166210138134) (lf 34638307581975) (lf 34638307581975)) (lf 15906726061) (lf 900822189384204346)) (node (node (lf 11879456905) (lf 1053952271081750600) (lf 11879456905) (lf 11879456905)) (node (lf 125908377247941) (lf 107764488126532) (lf 125908377247941) (lf 125908377247941)) (lf 3195149) (lf 13690830872)) (node (node (lf 4228112407) (lf 7231754255613330292744) (lf 4228112407) (lf 4228112407)) (lf 53331750412361) (lf 3424597) (lf 7822338307344378200092)) (node (node (lf 26941055082509) (lf 936825693675896844) (lf 26941055082509) (lf 26941055082509)) (lf 15369789635) (lf 125353654517784) (lf 13690994764))) (node (node (node (lf 109960357789828) (lf 7379562422871689527354) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816351084699) (lf 7453205266386399789082) (lf 102816351084699) (lf 102816351084699)) (lf 1974385) (lf 109960223211592)) (node (node (lf 46730922074117) (lf 112156629221452) (lf 46730922074117) (lf 46730922074117)) (lf 44535120453701) (lf 3326231) (lf 954873077803057176)) (node (node (lf 11476967587) (lf 74770951618568) (lf 11476967587) (lf 11476967587)) (lf 131955422757008) (lf 3506533) (lf 8855491083462813499420)) (node (node (lf 3288719399) (lf 720652910891106316) (lf 3288719399) (lf 3288719399)) (lf 129757741859012) (lf 1026906486276390940) (lf 16107044954)))) (node (node (node (node (lf 1335429) (lf 8633895976193365557292) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 693635710636474388) (lf 132504104607917) (lf 132504104607917)) (lf 1621361844068057160) (lf 15301959780)) (node (node (lf 7527046280383705464964) (lf 9150666026733141884986) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1441187618913386528) (lf 7674593220167616217120) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 8121147495) (lf 1117009264881107028)) (node (node (lf 50031738724379) (lf 9150611997831264501844) (lf 50031738724379) (lf 50031738724379)) (lf 1053954476615417994) (lf 3309873) (lf 128653330300956)) (node (node (lf 10846928735012479320070) (lf 101164197134344) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 104576584816600607743361050) (lf 3506553) (lf 136351656640566))) (node (node (node (lf 4630585349) (lf 8486403088396713525292) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 7453367392674450538516) (lf 12282388627) (lf 12282388627)) (lf 7315742821) (lf 1053936880133685292)) (node (node (lf 5435957261) (lf 918844281589432392) (lf 5435957261) (lf 5435957261)) (node (lf 46734412161093) (lf 882796791127900198) (lf 46734412161093) (lf 46734412161093)) (lf 3195139) (lf 1035953267949748324)) (node (node (lf 88521223397517) (lf 8855491124144743727206) (lf 88521223397517) (lf 88521223397517)) (lf 114912724033677) (lf 3260743) (lf 7379562406379015110684)) (node (node (lf 129205167055019) (lf 6272559594774731063308) (lf 129205167055019) (lf 129205167055019)) (lf 193520556802128) (lf 1105944) (lf 131954281152576))) (node (node (node (lf 188423) (lf 8855274924974350483510) (lf 188423) (lf 188423)) (node (lf 12349530278) (lf 114361557975062) (lf 12349530278) (lf 12349530278)) (lf 15906676941) (lf 102263910301754)) (node (node (lf 14027202705) (lf 1053952271081799752) (lf 14027202705) (lf 14027202705)) (node (lf 8412670172896167502018) (lf 936856480001867844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3260687) (lf 15301640216)) (node (node (lf 53330676293661) (lf 5682263782215928414216) (lf 53330676293661) (lf 53330676293661)) (lf 62128917192781) (lf 3359067) (lf 8412670146501176623132)) (node (node (lf 95119232770189) (lf 6272586616372495335436) (lf 95119232770189) (lf 95119232770189)) (lf 15504007331) (lf 10470088732) (lf 131955086458956))) (node (node (node (lf 352267) (lf 9150449853951027707962) (lf 352267) (lf 352267)) (node (lf 102816283967642) (lf 6272640667264605274138) (lf 102816283967642) (lf 102816283967642)) (lf 1657386792527724592) (lf 1026930672914726923)) (node (node (lf 10537312403) (lf 1117004865827766348) (lf 10537312403) (lf 10537312403)) (lf 44535120453641) (lf 3490077) (lf 1080989262411497496)) (node (node (lf 12013854883) (lf 5903651732698609958920) (lf 12013854883) (lf 12013854883)) (lf 12544308438262509879364) (lf 3359083) (lf 102266124582956)) (node (node (lf 4228243495) (lf 747674508655378444) (lf 4228243495) (lf 4228243495)) (lf 129757741613220) (lf 12214919222) (lf 15704342624))))))
set_option maxRecDepth 524288 in
private def p17420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f2592cb2501f52dc6186807696b70c240374b5781a6050c1a0809c96a7010c07d4b2989b6138c265854316512d360bd819a965301bc00482ea964b13b427244938a46124a58fc40305560bb2574c53109692b8e1b584868b6b115425c45b388be2bc22d8c0d3067e027a2d7c4b50a620a6a15bc2b7092d16ae06e83728b53045c07345a580c22c7a260c081098112f603184bc80030d4400041b580fe06d22d1c1f9164916760ff8b5a8b2f053c5a94591829e2d322c5c35116ad01be02e806e80d70174035406d80ba01b2038c05d00e110b6255842c885f12ac217442b895610aa214c4ab08510e76256839c873312b41cc43ef89360fba090c07d0241067e030819e85df018c17742ed80c60bb2047c07b011d0c5e040831685d7018c17542f380c60bca178c06305e1068e03081a2834301840d041a580c20692088c05f0221043602f810c821f017c087410b80be042a048c07b0121160e1af8ae2870712741c14381893a0e021cfc4ad073d0e6e256839a8aff12b45744275895e09d21bfc49d06fd15d62ce85908adf16742ba45338b5616a2274c59709d1136e2d184da8977168c25d45318a6614c2291c5330a45140629985008adb15bc2b645638ade158a2adc56f0ab515262b7854889ff15bc27f457d8b16160a2a3c58b0a8d15ee2da857e8a4f149c2be45518a4e15422b2c5650af5005e2d280168a6f169429b450b8b4a142a25ac5b3096916b62d884b48b5316a425a45a78b4e12d22cac5af0969164e2d684b48927165424944bf8b26124a00bc4bf002d12ee25d801682c7030402e816281cf039c02f8b289687019c5a14b09810e2c2218dc0890635027e041809e834f019c0d3431f81120c7a0d7c067035d06ae03381aa8353019c0d441ad80ce06b20e4c0870391070604381c08387021c0e14aeb810e2baa0e3c087038d01e60328078813b020c04e409b8106026a092c085024904a6042812880eb013403a4ae580ce2b925b7c24b1589058e0b1806a96db0f8401a4b1d81862c725b5c451090d28de51b8131025e272a51bc9f9026628da5a4c15500c2095c5a44047808e033457d4b6988ae07b2598cb310a4b15942924073809601ca27dc5a309f52d9e042858489bf05d40cd41c5810e0712054c4df01512bf60258afc8b0b037c05a44eb8b0a13aa5b2c3150f8d2d8e03f8b3896c314e426545458b4a151218ec08906392d7e11080b4965f02a4597810c864302241904b5d80ce080c05a4b5b82aa01f45ad451384ae144a5adc0e704ae2ce25acc4cf0a2d1306061835309812d5e02e82ff05d9137605484dd099e01ba271c4e301512d561c4839696a7017408b810c89830c0402e84c0968b045c5a244db89b602a258fcb1f03412d46082838c8b1f16ac2c78492969f017401e806a8a3b133c28e4b4d822e03040fb8512964b0a5c10a451380ba2cc42b28513033e00440038b249663017426984f51661150e2938542969714b414f4b3d81a208920b1cb3d02c52d26073810a836b09c40da4b0780ce2c1a5a3c07f03692d1602e80c1029e058c08584f10a0d145604180d103c61452296c59b0a592d0e10181a6968312d42cc85ab0b51129e24c837b074a129a583c203160d14a658183c08a4314842da85288b3716742cd44e189c202a22aac5ab0aa92256205889489930a642648520967f03540b4450f8b2e143a59ec507099f165c2674b1d80c22c7259dc11702c52ce602f80a9165e0442599c5b50a412cae06e816e963b00ec03544d78b4a135a576cb1d0425163624984b515da163228ac051013514362d285148987018459944bd8a1a144c25e84c309961504595453d89ba02a2260c0a909b6137425e84c1099614f4595cb2b00dd2cde2cb853c966b144c2b28540966705cc0d04b3180d600140854b2d965a02a2278c59709e12cbe278859709b92cb626f84f30215147e261851e9657002417644ed8b4613b258dc06b01522c6c2654b2982a6042a593c5a30a1914e62d18538824f02140934b25821601ac591c4ed0b46132a282c16301f61414273c5a509cd2c862618512963f144c05484c309c12c76054851b1637168c26d4b0782ea069a03bc06500ed162613284a8898b13142c4412b810a04aa0bfc17f0302125a263c3bb160d129e1c0855b094e131c2cf4b19875e05741e045298a520a6a58bc11f026d2c46119824e878712d41e18b110b512c562b684c70a5e0a6a589c17b006913262648528877f0efc2aa8b118b5615a2587c499094d16462c8849289fb13f42abc59d0aad13e626384f8961b154c2afc5b50abd2c2e13d827d0482070a10dc223043602d21f2c02f00620f92584c1850412070a583c167012a05221a2c3b708be0b5c1a24b05877e2c0e2cd859d0ad52c0600e803105c101ce03280d700e52bfe28685a30a3513ce2c284f28a9708d4126417b82f205ec24b40018012000417e82eb0a960d9a57ec0d515f70194039407581aa0194186807495f3118c25c454b8a72168c2a54af7896a0a642d485ab0a552bd60cc819300692bce2318af1877612e2577c3a7095a0c542208399096a157c576c5b50b4d071610481c495d705f40e04ae987460e6a43ec4990e831284253473b8e820a04144873a8e831d04142887c95cf110c4094273895e08c4146828104e52b960be8207035d2b8e22383ad0659) (ReplayFast.packedGroup 6 0xebc1148283093212bc212862f09422c3c2cc85330892110c22686358d86119c360462f8ca22b2407a85c4884b0ebc1418499095e1094299859910fa180a212c089010e2db4221862488470a0c24c84af0b3e16b443e8650845304ec31782290c6e18d42f183b3050a08c425084af093202240438b0f0b3214cc21d8a470b1e0f2421c863f084610945624635894218ec52383ab0112020c0428b0f0b32167c2aa856d143a0e041bf815901e20f1c0a583bb0c6a0cac1928a06845304ec31c8229077229c2114c639045229c62f1811f0bc6170c05580850c7629ae0b5815d14dd08a60418085045104ee134862d0276273c2fe4a4989322812523c37b0c7118f604480870c7928760418085028a03c452d86388c7b112c220863d16da18fa50cc4991681273e4e786458c8a276e041808708c2302a4e7c6130c51191620a861e8c27020c043821f182104ee09d86048b7b020c04283b9045304140a5413b84d218b4309813b0bc2191450c413b8b7a09a43168613016200ac0d381cb0156022404381b313b62fbc114813b16da1194329c61f0816188a09dc3a1050612bc24c86530bf629c44e780f114d60edc348844f011a12d4280813a939f020c04289cf13c9276e134862d0c26276c1534a05974a164a2dec2690c5a28142de4a19816200ac0d38087010a292453f8a8704ae180a502c61313b527860e981cd1409276e055816a8b7b09a431686130b7a1784322c11f0c2d16f60e580ab0112006c043802b010a16f40d9864513c2276c0cd824b16da2bec2ed85fb0d6e05745238a19022a25fa322c1cb016202ac11484b908a218922dec0b10056069c0e580ab0112020c043808513be292453f8a890b7a29ec0eb8a830452121425c8a8708b62a2c12b83270c8916f6043808514da092c5158a1d022616f24f0c083010a074c0e689e093fb27f40e78ab69457021c6078bb5026204cc5154bb5981e020c04389bf025e27c2538cbfd0bf5184e14184af010602145388abb0776052c0788105097210ec309861b15930eac5da4a71816200ac0d38283095e072c24c8083010a113c5648c15096e0ee46098c17028a05645388c19183716b42b683c098330224043864f0d46286c35b4a718112006c043802b14e1305e25780f117693056564844f050612bc0418085029603c40828c13176b12642d685930ab62ed2609c4990c922d065a087409593020c04283a107620eb40a581050d312aee14184af0932020c04286450d1a1d042cd868f0b260e841d5814b020a1a22347c089010e110c226868e94fb0e041bd864a94d700a400d8108943706cc18a8a1b1591296e1bd83809437296c12b8aba941f0f340d98315085d276e0418087010a276c53d81cf14f9277625b8148939f277412b8a0f148e04d44e749dd810602145358a1b026a2772608c45d03d9303e0418087010a277c5368135143930362be842a973b0d4c5ce4c0b832e07ba604c1b3180f2d7c21544c58b2a131423f468f8d222db43474bfd823e1aa2538cb6d0872066c518c49504a127ce20a862893cb020c04289e517fa28c409989f293cb27945384c058ab6167c43e46518112021c221844d0ca2194a601c379069519465b6865093db04d409789ec980302c4055822897ff0dec5dccbb90b25287e5e5837e93cb287c09a89e497fb04bc09889c497f7081c0be81a897f32c8c0854b438faa05d45a1819b17ef0f4c5fac233092d1f561018bf085831f9c3ea82c10f892fce0c18185830a125a5f8c17503512fbe06d82a10449062e0b8818a97db036c05a4beb82ee07025f4c3cd07dd2f9e02c8b7497cb0c9c19289c697c70a1c1078af697272e4c1754be181ba033c4e64b6186a20bfc5b082f0965f017c5974b5996b22d1a5efc05900692f761ee849697b70874231809703d9079e0f3822f81a2027a113c22f015e089a5ecc23b04f12f5e1dd809902992f5622884b897a7034c1bb42e988b2121a16fc2df00420ba25e8c0d3013d2f3e15a82e0979b12541fe4bcb8ab616b25e4c3a307812f1e0cb8250978b08d41284bc385ae0e32216c4430b4e15ec2164bc18b2a15f42174bbf85ae0ff213fc1bd04fd2ef61ec80349777156c2cf8b0e9773155c1c04bb78ad215ac2aa8bb58b360e042468b0e97670f641eb803496bf15ec2d3434f87020dfc07882bd029a0d3c0ac8355078d086610c8b5e80c30e940304bb188da02d2296c52d05352ebe10f8486975b12d42448b0e97570f541fc4ba9846a09e25d3c177038504e6144815f02712e962cd8b0e96430f34217406186f60e7a006c0610a822cdc590853d001a06825d1c3bb098e02d404181489743014c04e4b9f84e20a4a5cec2b106022e6e1768b6196c201ba5ccc0dd01690a3e0fc8297051d2e5e01f80c3060e01ba5cac1f9052e1384292828e97272d840364b9188c60d325c7c0ed046a04a20b1c29702a2058a5c6c15704ae042a5b9c19b046e093a5b6c45316e50f8e1f18b6c97170ee425c430f861e01e259ac2b705c1068e59a81a2971308cc126445588aa10e25c3c6e3170b11545784b8387aa0fda5c0c3410971145e28b84f11691121624284b896ff0edc25c4b7d88b612e2090c27102aa0482116c225045a2dee22e81ee96f3116c57840eb821203ac1264b7785560baa5bac2b705c92dce1ea8438966b2cd417840fd89ce)) (q (ReplayFast.packedGroup 6 0xbd453d8b8106e5010e05682f506e6005c1c38067008627fc19f8307157d010e0338a5901ca02b41b983230076024426c84f10b2d005e032897b070e267c5b8898f029e0394089810d09e2141c27a851f09de0bd400b89b1019201ec0b2812d026a2564064806512f6053c0728113021a13d428f84f300ce2654056805b0032026c0e5804313322e6c0ee836106b2266c2dc81f70151010e064806512f6053c0728113021a13c428384ef0a1a019c4ca802500fe07ec0b98b2f168e0d5c1368165025204bc4c0401780ca263c056837306f211dc5a980170082010c4ac833f1351005e19184d700ca25ec0728067132a016c0488959067e26a41998b9b135e26641568016973702b400c809b0396019c032899503ba266c0fb80c70425024609a809096a70c8c27384d700ca25ec4c7811301ca04b45cd8959067e2d4c4d4401780fe05cc00b4b9b8082024605d809096e301944bd80e514ea0a54032897b134a055c03389950542266c0fb8257022213d4292829096a32a0c4d4830313612d06032897905ee25f2541c2fd15052b5e17c89788b23095c2c84a4386122b7a261c1fb098528f6056833d0cf60dd24b6c1570a25258e22e84b892bb26cc194895c8d730e9452d46af804e0064172845f05c10e1e1c380f70d72104c35746b384ae2b72357c4190d66291c357438780ca01ec51e80f7070e258c4b6496b8a7e2cdc279853d001604324b1c2f5015a0dcc1bc8397027a0194033896312d611ac20186bd0d910e1e07b8a3d00f60bd40328387148626c21c3ca3d00f60bd407b806516aa0e5c1c38a8314f612e22b8c5dd0826176420c8570956f0f4c1fc4aa58806188235ec41308321af2541c2f9135929f60ff8512947b28f403d82f506020c1c07b8b5515be290e1cb8a7b14f928f6180807b05ea02b4521837314f60c1c5088a3c94eb02b40b74a5d829e26d24f4ca5d022e2a924c5c30706022b5a4bfc309133d01ee184807a92bf257c53a813313ed257e09a812f13d1254e276810a8bab29542e5c11514690d8e285818c827b0edc5e1407b85fa0194033899512f60d5c1b180ad0b96263c0b589a502ae095c0ff859d130204fc09e895912d601ec0728b388b970bd407b82fd00ca0e5c4bd835b060626a45aa896b022617742e5841905ae175233dc0270032116c22c82e28ccf0ee45a8464d8c8225844a7813112bd19063208955026625fa320c135025e254a1e2c385097103de54283c5015a019c2df816f07260e4454186410c9a19ec33386750c6a0eac2b485551316031433b8a5b022a03dc52a8a4d08062d824c5c667015a05bc03380651306262c4b74641815a05bc3218641156d2b1600a80071735262e12b898a9577019417e897a8c9b02b40b7864d156f0c2403282fd131d2a2e22c83f6945f01945174a89899614e4175426784ce12a2543c46109712a1613484a89507099412f4a2f942a28bc4b3806512eb044c4ba4a2f942a01944c44a15945e045c08c8a14945f28bc08a8a508bf32bc42fc4a8192fa044c4b64a7f88a60c7a53ec387097129ee056837908b60dca326c61902c2181a320c64d02c21902333c67b0b9205843334a17822e046450b43c589520e4c13483c494230cec25c4571948e17521e2c0ad02de01942df86190c16181c0b083c50ae214c4508899106022ac2508c6190c0e16fc0b080ad02de0de41b9845b04ca17fc57885df05120a6c5bf85df0b7e019c01280190c22042407a8a2904ae2842538c1db044929ae230819714972f341264a4780ce28761e9840684bf019c12f4a0f89a214fc17f82eb001201b2147c151051d12f625e81a0940f01345b8433986720ad418d417f82fe069a502c2b9092d278e0ab811093af16542be84288093012403b49d387a60fda3a0c3f907ee01645e746c584720404128464585920b5401a4623881e188a114c1d50c2618a40ea864504511b0e4ed86c483ab075430246a78956119c331468f89320ebc502465189460f3c2c6464f87f2125412641d583aa08a6114862c8c9710ec57885e48c93110450745c58796126c2c644238846275c19289d288470c9c1948a64845304ec25441d58846193c09d8229084617142fa86a3093202c40418087005602141d4811f04620a0c2578a8513c6292c0ea84b50a4609d412b81a7150117162de86990c9e08c42508499095e022404385c5096e0e841dd868d0d460dec32486b703660c5456246498112021c5b684390d620f2416284bf897e156c1bf45c58c9e12840418085029603c42e245ef876228122e2c699094e1a8a212c4590971108e11484250b8a108c1418499095e022404385bd0be20e8c3a085990a66110c22685fb16da17da211c5c50bde108c1d583a30d2d108e32481590506126425780890106108c2b683c706aa21f42cc85330876113c34783bb0695192614184af0162008c0418085028a2e8c0788abb089e2b2460945ef827617bc1d584230ada18d40ac82a48bcb113c34745c58506126425786510bca16f432483ab0b5a156c2b683ab0106021431a81590b8a051231ac3ab078117160788a7c884b04ec212864b023e04b4055808514d61712317c40b0d4d1096114842509320ebc14184af0c5e11345a0462f89420ebc1418499095e28140448083010e10ec227844908861a3c31a8b6d0d3a0edc16b834c884b) (ReplayFast.packedGroup 6 0x69a25dc4bb0a6a0b1a55dc3d307f52ae622c8ab691ef11641ff48ef91ee23ba2a3c54706fd0cb61bd8315057e0d6c1bf832d0a8f151c2ac4911960a2c3a2bfc37b0afd027e0a3814b019e027a478c01f00660b82477c8f1075a0e8c47748f191e20e9c4884aab87a6125a45ec8bd075a231a547c7e908261f12434c4a1093e21a2493c3ab074a249a541c083011202ac60145c9802e172253fc3ab070529ee1d1891494cf0f3c215427d810a021c13e4a65848200d4091827a84830904121803494c305bc0a4485784fa021c42b4a59828e052c067816e8b4316845d648598402070a42bcb0b041209f22fcc2790bf2125a424c2b5063d211e4238441088610f4424484d909a110c21e88589097215c22084431095215e42b844f1219283e0b382a6933f117c4cf4939895a283a485c53310ab14ac14f484d9282112442b4847908e242c2278854908f111c22488468ee71dcc224844510991dce49c844d10a91cb63b9844d0e5923fe52c83a7074623fa52cc927075a23ea2a4c2870a911d7622d8b7e8a5314a4587472b887e110c395475b8eb60e8c1d4875c8eb724441d7875a948711342994061874a01823b3c3b30ecd01861628060947b112c162832e8ecf0e941d58766943f01641724a0f86f60cba506c2870b5923de1d283b1075623da4fec9fd0aed1a3e221868e94170ffc1fc82db1779254610284868a9305841e1432f893a287a0e9c2c5088212742d6859312a215242b7832f03a60f7a3acc43f0eb124061068355090d2116422844d0896211a422c84d089e24023acc443088221123abc75914161d5c1d6875c94170ebc1da88f08eb30ec41d583b30eb10276028809c940b057c2d749ff841a07aa482c441087e24124fec55b070525f6220897c93ef2f2c1c149e1882620124d9c15f051a14b2343c0170d0d26c610081c8855b0ab414f49af96962c3a4d4c43f16410d3e1dd85990b3e15542b6834e934f0ae415a83f6933f0b444e9499b81ba0de24ccca05064125f61e7897c80c30dec0308b0d06fd159e2af8566932f03d4253499597760e0a14ecae90539262e58183c6930315d42c0842e8a5b14b443e497d89562f024b7c15f078524f621e893c8bd3005c2f44675802e19d24b6c49b12a125660be820703912546255843f079a2f0249dc941088a24ea481c0c5141d1b1e4f089fc8d7b03145b046b383fa2e7a1efc43f07bd02461428090831700f40c546af88b62b8a0dac1fd0369168e06385a28d4f11645d5463d889e18f233dc4af0d4d19060278b568bf310cc58445f3840e2baa2eac0af038600cc18f45bb82ea069a2dcc2bd062115c610181ac8a7f0f5422983f88a27030c25e450d846a09ea177c2ab05dd141e104843508e912f656284bc89af15541c043df858a2fa21c3c38707be111c222890087bf0e1c49c844b12150e1e21e8441087e240a161c41705850bee3e9840f0f990bce3e582c38836202a0b2c2c505861f0a0acc177033502461d48b1680f70f7c01a4043840606a200bc0650086005c17a807b060225bc0b282fa80f7005c18081590086005c1c380f105ea02b40328027003202444a8813509ae0dcc179897d05c201ec1c2814c89af0e1c02180650122254409a8159002e03c417a837d00f625f453d84b906762b5a1bec3bb029902460328043002e024417e897c8123019417a809115ad0bee55d897c85e72d0417d82ff14c903f61db838c8087010c1c3801701fa0bcc08982f500ca2a0c0b2837c85e703f41c382f505e603dc1cb42f381e202b4032802500320e341dc83b702d616ec092809d0c8104461d2837b06fd03f607e82f5002e0e1c056806700ca143428381150a260e4408882f31306264420186c90d7a0b5c1b942f3870a0bd4033806502ca265c20186c908361b1c33d84b88223045417a80e500ca10042b88a3d09ae26cc1a982b100ce01944cb82f3134e14fc0ab825709e604422b8c11505ea0f14289c02700320b9417086af148e019c03285130806265c0b289828a271a6c07a85f88a1b0e1c089850781ee15c226bc02700320cdc53f82e286fb0be44c64359829e031c5974357853e0f1c156c56d0a5d03f617e8016812302b419f837280870c0400bc0170086262c00b804305ea02b41848ad9147a28441b9404385ea0e1c00b804302ca024407e811501fa019c1848ac115a62b740fb80c312d907761078287053d05960568a7b02d60436578837281530c1c5214091854229d2021c017070e010c054809105ea02b41848373156102a64fb80b914aa019c54e80f10baa2aac0ab8a7c81230c241838ab1067e2ab2021c043012202a207ec30914cd02a600b83870232019c0548ac114ce2b4c0868b1c812302a40b280910086005c1c380671582299c07280fd052a1acc5a240fd81e2299c0728119018200ec17a80b3015a009c00c822517ae0c1c56f806b05c213341be80fc82cb024400b8387023216ea086c0e5099613b42cb40918086005c1c38119018202b40338025003204b409a812f01522b045338a0d151e053c04d8129039609b4048851503ba2ae45668b4f02e207ec5ac409194ce019c56080910a262b72054c309002d02460fb81ff15a101ee03d85f28087005c1c3811900760bd4056837314f60c8c02180a909720cec1838a0b14c2024407284d915b613c45c640a9815a))) (q (q (ReplayFast.packedGroup 6 0x9f4144828b050a195430186308d6b02c4350c4a5072d186e05884a506d6186c33c84190d421a9230dc36b0c1a02c41b5861b06aa09f431485f5094a12640448087010a104c20c86a10bee1afc33085d708ca2efc08f815d0d8229dc2138a6c8d43116c33283968beb008c041802d003600ac1d086a10d8e17c41d185f48d430ebc1d486a28ce302c435b8c1508ca1ac420586b4826b02240418085146e19c453b813513d51a4e04180851472289c09889cc8ce302240418085146e2892332c3b705ae2b0a329c083010e2dea31ec653016117962f2863d0f0918a6055862902dd18b61bd828317710a76140829c8c53288c5e7802b0c06006c0cd8a2317a618a4301827d084a188a314c0ab028205aa311cc150162126430b86250c5218142fe81b30c46106c141860d133e183c18a83a70859180e4e780b08ac727cc058452784fa199435d83a3095a02ac04180850ce205bc5308281028a0ee41dd80f10d421a4c24e86b90ab616b431e844b0d8514660448087010a2a8c1388a7683b307640d985630a3109ce01c841f17fa149c26a422d88922f8a0f4cb3304e502a618080a8816318b42c480b103af09f430240b1984612a40f485e10c06182414680b103ae092c4f241d7815605a2058c0b118461824301828d0156020c04381d683d3180c30480b10156020c0438c2504fa092c302828d03af08b40eb81e8984b020c0428145015605ba611c2671445242e1d78285095e057c4854c218cba06cc3544a2384fa08a24afc95f144525be1d7896e83af020c04381d6983f26ec1f689c6983b066c5e74c1987120b92539c54314e5282e22f8a0a982f117c1fb4771895611041da85328ecb1d941d587708ebf0ebc1d5875e982b021c0448b6c982712ac21e8a489743184c0ea4b03842e2c0a19fc33f17412f0e1b78486934f269c18f49ff84d20a9213bc2770bf10a965e182a485330a041468273053206c44ff4c11851a12bc1408af683b30a0c0ec4c0f88c2065c55b4c0d88c20fe2108c211169d302e22f83fe9807021c1048b98834b07fc0d24bfd817201ba539c1510192138a4fac20903911326139828d0991279e4f38133025e27d24f3c9e7026a29ca511ca231391288651081311465288e51a813114452fbe5f6880b102e10244084bed97da2024207880497db102c20a880e97d300f4036451d97e60702108c51d0421284e01c806c92e71124222883c84eb08c413a4965942625cc4b2430f81b20c3a103c17d040e069a26fc4df0b4b08cc1318055049d003600682ed001e00542d241ad841606b25ebc3af1835240607a83828abb15742aa85310ad20a7c48083c697a7098c5884bcf84c62e2215ac05905690cce1998bd295c7126c5714bbf895e057414283c28a2707dc28947dd888e1f725cac43d08821f7a486c44b121906fe0df81b70309137602e84dc83d3021c04181e90bf92e4e1a982b105d5284e08c811714252d1e061806e8a530eac2944b2d84c6097a359c2d313a505560aa86b28ecf02645a34429887e10a23adc7670eb5290e22f8bbe832311840c84651895619424b5c05f1659240e0a88b94885b12ac216434980be25aa1a3c349096e0d1a2cbc11712060bfc2798597002600145c9421d8936290a10bc21d042e02d2580c057160204225e5c15b012113f602b82e081230ea41bd80f5070213f40484bc385462e961028bec9283057c1d783c0921f243c4a084471219243e21e8441121d2d86026807694c302140418a609587020c044834c956b0f5c16783f6942b0ffc1fc83d705c124e61d2893892e704640898972917b22f41d583b1117d262616e8b6083230f640c883f892eb06645d246c7829a052407f86c683b306cc0ec4967942a26244ba896694030b3c1c646c7810a00d20ebc6c7158628040eb8ab494c302ac53042b581120ad25e0c45907f12ef605580b104492d0611c8b40977705dc0e34bb5846a093a15ac2b500692eb610f81f097570dcc2434ba595ea2e445d24b3d890e254459e4ba581fe093a5d1c4591746071a4bfc2fd12fd2e8e21c846903812e7e1fc849507ae0f641288b9b81fe00d25c8c237047200d25b0c2cf16c12e0611e8b808b63014c2d84b81847e00d2305c0170c152dc610581a896c304145ab4b5982c20eb41ad83c696af1b14128823700690cb6220832c96a704141294b4b847e125a5a3c3bb17212d0609581448bdf12642f74429879a10a2597c419082a1f4248ac26b049923ee13482a491eb23ec1d283a711e923ee48a83b111f52c861048278960b04145824b1d84360aa2576c47d15d92c5e24b807b87ba01ea586c2cb071927f602c82e30066066a3f1c3ab0fc50f7e16289fd07bd158e2bd842a873716b42b1839a9613102c3fe4b0584d6093a581ca0f0169074e25581d2909f0e943f841d3862a074a3b9c773087a110c21f884e92270eac1d1891295d70eac1d188c495d3105c3c14ae38b2a0f3460645618ac215fa56fc0f10705211615b82e28eb31d644224add890e01cc1884ad782ee2b4a0bfc20b02fd2836255844314192b4e10481c295a3110c3c24185846a2ea4104818503852b3654288148a9312742a444c5841e0a1c2624ac5823a1432560c103033209421dfc2bf06b60efc08845618ac2155c088409f813e014c0a5439d862a0e7247ec3b111f92afe20385358416) (ReplayFast.packedGroup 6 0x10165cb89c6852300bc29d424184aa06aa0fecb97129d067e12b819e8343100c0d041f98862125a0f9c025005202dc05a4071939a2f8406c89b9129e045c180807081c3038423785ad03e600bc0d440e183e600bc07081c903fa26fa070c02903e600942d68031003a00bc12081a900eb101424b406982ae271201bc9b9029e095405589c100d2045c07089c500ea0a42009c157099e017c06284c9137e132c29c800b0026136c0ff81f9137a270401b894f0a9a2fea087c157022e13dc2c584cb09da043a2c5c0c5061201b227bc1570012001401e810b137613dc3ea85430a9b10042c589c88193081405a40c5818a03242a645ad8ac626f22b2c2f716ed0c3617a830d163e271a2b1c1ff1389154e5f981c8818f095c4e240c3818e030c2a6c9b9008a253a108c94f138a0a5c0fc80c10b7626ec01e8211039607344df817d15ca070c4e48401086a2e744e54545840e01fc4df429181820a5c59882908a7709540d343ed83ea15144e0407583f2270406f8b5c809b081c4df403781ae2bec4da80451372297401080370096013460f89c5061e271c4e68303008a26e4064805f01ae27241a882ab07da14ec59b853709920b1c4df8323065210d418f4045861e2bf44e689bb1392011403a41fd83fa27122a2c0df139a15144e480db1372035c4a78117029e017406f89cd016e0bfc5f484cf099227122a2c3511391150608b89b48a33019406b80b489ff09b40968128899301fc0fe853c883b0adc5ef43ed85da100420189bd16e2007c57d4369807a01ba022c2ab085a0d4417583ed008a150c26a85410aca10b4037894f06d2270423e84c9083901be062806e8993100c4de820b00ce150c26a8001172e253c06a80b4885f07e44e2436980ca00045d240cb819611f41b4442d85fe0bdc4a7807580ea271a213c33110910f0625583c087bf030459d4335866a12e21e0c4ad095e22421cccbe514810ca61cc8a45065227321ccc32b064a272a087c117021d0d9602c82e686af0a241d78356862f0a244b742ad862e0ab21a5c3ab075e1c5218bc31702c2057438743178f6e056c38c42ad8dba1b4c0af86ca83af03b409441d3889620da0e8c161055a0f0209bc28705121ca205fc0d700f1000600081d6811b0a0c0d9820f09910006136808d13b6000431140b188be1992046c0010ac6187a016c5ad09fe04da011c37b003703d41c040018162023400086a9182a119431786a4800302c4000801b0c52020c0158023005a1b1c04683bb04fa19ec0428145020a03c42fa8499017e30544ed86630d3a1794316863e817f023431e84650c490236000801b0c52020c0158023005a1b1c1dd827d0cf602140a2810501e217d405880bf03a20d2c0e5864b0506023418b866d0cd219ac0e9866e862f0a0c24c8a0d0b2a156c2be8365062e06cc0448087062a192455185d702c21ac21b2c68b0d721a221a5c0bf0002006c31480830056008c01686c7077617d4058834b0c1e020c042814501e209f4082801b0056008c01686c707760744140867b08820c5c2208083010a0514078827d020a006c0158023005a1b1c1dd81d1062a0a04041827d0cf602140a28105093214cc2d6852b0ab60d942e7869902c2146414d436581e2296a1a5c3650bf9074600d802d05ce19ec04480870cb6197432c866106f60b1422583df062a2b2c197818903a2194c31840bf8002006c31480830056008c01686c7077602140a2810504fa03c42fa80bf0cb619741a58658817f000400d8629010600ac011802d0d8e0eec4ed8085028a041407885f5017e18e43c2863706970c5435c837b0aa6157c1cc40bf8002006c31480830056008c01686c70776276c2f2827d0cf602140a2810501e217d4058849905060c5c05f8bff0d110c5e34b8ac90d4502fe0d982830002006c31480830056008c01686c70776276c2f2827d0cf617d4058849916be18a40448087062a020c000801b0056008c01686c70776276c2f28085028a277421783c916de0fe2046c01b0056307451140018c5217d4000808d017e09f418b83650bfa0d2c2f885e70bee17b42fd81b305060c544b643658c2618221a5c60304fa19ec05884990bca16542be85fd0c1e0d2c3528661026a1b021a5c6170c4a192430243178002023405f827d0c1e17843148089010a185c31286050b82047c0ad831514ed04d60d98134817f119431e408d982a000431485f50162126413e89db017e02342f385ed0bf6178c0d98315050610b2046c27d0c520224042808d0f0a18fc2e18631062a047c53b815d0c75023613e86290112020c18b834b011a0d942e38663062a27e40ae865e86cb18a40418085023e06cc4ec85db02ba19c21a5c65903661a4218bc27d010e021409a86590b9a047c536815d0d1904d60448083010e02140468a0313be0c5408f8662817f09f404180870ba217c43458639011a30844f8815d0d45000604480830c360d1c22d834b076e1ad4168801b0052042419184770c5202c404283170ba217c435186970d4a057407a8135081628e44dc830d017e257c4b0800117390c5e0448083068e0bd400d802908b60d2c1db8109057a09f433d83230c5217d423b80850bc228ac09a895f06a60ac45c9853b166e15142a68317084e180c32a85d30d320d9407a86928cab02c424c8533127215a458c85ce8c07)) (q (ReplayFast.packedGroup 6 0xb6407e407f8b4a2f3a03ec233179e098c5e982a304b601545a1406d832a2f12035ca5f147604544d04069843e0a8a02fc1611791017622e846306e9013616782dd07162d5a022c23901fe2f1a01bc43d14cd00a623083fc804f0a1c10e4013832a041c12840118eca0ecc1d7891c801b249c53d891c801711241e781d8800b080c5838bd30449000e0068255005226f44da8003000a002c58389bb07da0132005c00b138100360018011138a001406f89cd005226f44da800d129e009c4dc81170006029c05180b709ee01ac265801312a500a62b18002804f000c00280db002310bc4e0400b885e000e00189c9136a00140068351139a2f8401b4003800a02dc006894f00ba26d44e28157001614f428784f1000626f412b819f0022278a001c003001a253c013803d137605d400280af034d009e4da89c502ae00344a7805d000a02dc00584db09962c6c2a089b900da2f82005c003136a271400589bd04ae1802005c545000726d44e28157000a02dc056800d129e00a412a8027137a011403f8081001626fc4e5817d00be271c15a89bb00062f844dc811700d1000e005800304aa26d403684cb09da278a036c00d129e001405b8b5a80d3042c5918b4e80bf0114005800304aa26d40ab8005016e00344a7805f1382037c06d89cd13720c1408b8bf900d9017e022807d136e02044e5807f137e002c12a89b502ae0014006894f0052017c5f089b9022e0a5c0858b4509ea04b429280c680bf001405b800d129e0c144e1825900be134c26a851f0aa211f41b382130646072c2ea8437092d017e00681fc808b09544da8157000a02dc006894f00ba136c29e84cb0a0613c4034804500be10144e04069936a055c00280b7001a253c02e8029139a2f8406f89b9138216a414b8903136e13fc1ef405f936a055c006894f000a02dc05680ab0052270c12c805f137600f418484dc80bf05d420e4045800a00344a780db00bd009e0ce800f84660982002c9c9001e0294002400f801a253c00780c3018a26f40fb84030089001600780c5137a00344a789b5004e100418089c504ae06942888b2709e6132c4f18005168d009e4da8069139a003c06289bd03ee00344a7820d08060c0428984c1139600dc01389bf09862c9c2658b97138e0c2c1988372804f300c2838435004e1a0c357831e80d3003c06289bd03ee00344a780c305fe0d4406489bf010e082405a89b500d216dc02e8b288193271406289bd00fe0d44006894f05fe003c0fb80c300ba2ca40ab89b4818b082c03380010169003e00789c0814308045384063840e2c1c0f7405f814226e2021c2ff00dd003e006894f0002003c2008043018a26f2021c00f08062722007c00f001a253c03389bd1392017c4da89c503fe055c0228a7d06a215044e189cd008626e2022c3010979003e00080c8801b003400781531381003e071800d0002019423e81af041602d2006c9b501ae270406c89cd08fa272417e8351008a26e400680e10195003600680d9139a035c4e080b70802272402289b9085e053c17e835100c6043c29c84db001e0bb2087c14f08fa0bf41a8851b042a05841a482f0801b272402289b9021e26f42018155016e035c06c89c1139a07dc1a882fd14ba00320aac10f000201940aa81af019227020d7c9bd0002019405a89c9080601144dc8209137e27142618aff0b4505560a989c108fa038a0a9c00100ca0322087c0451372082c5fd8b7117e229744df801f13762bec03f89c900c602dc06b80d9138227340fa81cd06a22bb2070c54f0a3e0382071c30f1399031e063812881c3168c4e240c5818a2d72063c26d051d03162b880db1372037c4e680a184aa26d408789c480e30f541fe405f818226e406189c1018a27344e1804385422caa01bc9b9129e045c01b89c5014202940338a7d137900de0008037040a161201bc9b9129e270402f80b5008626f401b894f00be045c108405f841626f4021c591138900a601889c9008626dc076802906a6272c0fc83208053010c4db89b501c2038c012802902aa01c405a805f139a2f845b380d9137227044a7811706b1017e02f80c71371017e4e4842d008a253c4da80e100be05540f9807100d22ca2063c15500e207cc0a989bd139226d402f80e1003a053c2cb853d129e2cdc063415582aa030c10289c082ab054c4de89b501c2038c10489c5137e055c12b8b6282a7082c02189b701da26d407080e3005e07cc03a8071035e09540348b3880e300c403f8081137e01c44e540c7861a01da038c4350641010e0388043137a26d40a9807d139203840718025005208140f980b50a32036c06f894f1372273408b8351018e25aa038c9c1138a01c40618043137a26d42ce89c9136a00940148351016a273406c8be1129e16444dc40718186010c4de89b5139200c44e2825702aa0d4c4e584710641010e01780710482030c02189c0848301c4148802f04820552148c9c9136a0094014802f06a227341058b990b0a06bc05a80d9006e253a0aac9b500fa054c07180e1167101c64e289c9136a0094014820b03e605541a880b5139a2f8403880df01b226e426589c1129e13b42d4811704aa08420aac20b03e610044da815300fa272402f80e1004a00a427084e309b614942a184cb052202d403882fd05da0ac44e58155052626fc136843512b1) (ReplayFast.packedGroup 6 0x62c0c6844d08161af434d894b02130eac2a440b3804a04a402f8607128e28d41258a9302e200f40c5818d050e11342058ac90d3500fe30580650b71006607b8607015a019c032861902de05844c181151452006454f80ad02de019c0328983153a009402f801704962a4401e82c10d7a010c266840b002a0d8a00cc0ad02de019c0328983153a1864012860b002e0d541858a9b007e0aac00c84cb099a14e429b80b3093e102c587812d058d02ce00b82ee803302b40b780670c160c2c54d80651306006400b80b300722e5c4f78a97028612141bb83330ece08aa07bc6070212019c07b80ad02de293207bc1290c42181c07b810982c2186207bc0ad080605bc52a402581ee18aa00cc60b0252181c0568067004a00640b48393071e042430c85df02be04bc36485dd0d3e03d45148403146904be30586190bbe181c1c78129025e04cc24f8b0f0b3e15b44a041338bb203d434d412f8c32177c1d78607025e04c65db8940825f182c1c78610825303dc315846b148e04a4313412d875a262a094c4150c39048604c846303e1045e6028a7e821f0a0413a405f8b7e181c08781170242017c12f864680bf21f42cf856d0c32017c34a41218c0e045c53a8a2f01e218641d58bb703f1045e53a810f0952181c34f8619145e03c40fc85690aaa1ae4355410f871e12a4303806700ca005c3438121057a29d408786670bd21724144815b022e294412f864304ae14b2087c675021e03c43438017025a04a42cc412d802e21f412f86428253155435c86768243097c53a8065021e048433a8389133a27a42e4412189521a1c00b864309422c3c2cc8555022219da087c06512ce172207dc7d31016103440840ed892a039e0bf840681cb01645b940e385060a1439440db8872082428e40cf814a02f2066c3d902ea0fe2060c0c1026604c451c40c1800604bc4fd40bd817a2cbc1798808817b205c16187d2817705140c2812a80c30c5403040b98936127448f40b7850a0c7a04dc87511760a3444f408f87b6125a039c423021e27541958a6880d7205c3c7820f0f81018e455875302be2382020c1bd16d100ee391840b0e39001601d8bb514be00145888253049e026c0bc81cb03be075c5638a8d008e01ac56a80e30a6a2af2002c2531476282402080b914be039401d8bb5000a072c127823902522a340998063159e02f4047406380762ed4002824f047204a45468b110396297c0f281db00c601cc5638abd01c62b52002ca3b1412010405c8a5f01ca00ec05b8acf01b6001455e807315aa2e3427784e701f604cc0608a8c80e701cc03540b79476282402080b914be00ec5da820d016e17cc55e8ad504ae03345468133019e0a8c05d40cf81ca2c9407340cd807603065c7824e816f282451d80b900762ed456380b702662a3409480ed049d02ee59f806a816f073c05e8a3b0082297c072808f811e136427480fb15fa01aa04dc03b00a202dc04d40b99476297c554811300762ed412781d7151a04bc365403b947604b458880b904a62aa452f81130076282402080bb019a2b5201dc04704a602e45548b11025a28ec4d0803b0232030456a8a5f019b054407280fb0a0a139414b84ed159e2e345838abc8173081c05c40b79476034406780cd159e2aa44d0803b023202dc096816315a902de52f80cf155228ec06689a1023200ec0688acf016e053c51d80e5049e2e3c546812f0a0a0a5c56a40b99476268401d8b11025a297c03580e5017203ec0908a8c817328ec01d812d01ca03ec27584d1027e282419080b8840f2bf4129412189ca13b427d8ad51692048455e8207158d0c861808ad8854b037c1bc41bb84c60a92016c2890059061e0dd818681230574048430d82be047c186431f86f612bc5dc430d851a148413a430585a20a4a17fc57f0ace2502148c29103e10bc624a80ee85db0ebc5024275851a09d208dc4b109f215b408d8309078d0b9613e8b0a80470e940114205970a0812064c41101910b6613e89fe82730ebc09c42c186120da215ac3510ac90ac61db8b0c817302e4509403980722ff214ec45d17590a4e2298b828523034c19f428f893a12fa136c3a70739097624c85a084b30eac1df4255874a0cb2120c41913c108fe220858c847701545894225895e0a7210ec49f161d08560af835684270edc57c421188ba2e2a102caf30309080e1e583d1097506a60d487d507b20fe20fec22308b22f0a0fcc1610c6907de11d825c83eb0ea408f839a83e70af456f41d98936127446441cd85a22a2a0dac057183106be06d816e822f2a6452b81171325069e1328b8880e3114c03841a5895e08c42c7419f84360a9a0cec481097105f624a823f047a1914545416585a2302a0abc1570e4e0a043924157850e0a0c39b4155893a27da0a9c9ad064e26aa087c42314c503f607e810f0fb100be00f802f0211051e017803311e2282c172410f858203f415f87ca80f7040c07f807a8217015c5ba40fd82ca0b02074c321068d010e02183511511013e0a4804f028d038e0b98517036900de0d9803681c3065c5ab40d981d20492026c4b7009a2f3412840cb8196102420887ca81971f3420b88048193103440440c7806608240e04077805e00740cd404b809601da062cbb307f5030e21f8ae280db040c03640a782062f12052c45d175d028e51883fa8103)))) (q (q (q (ReplayFast.packedGroup 6 0x16c3e5846702a6164c2ab87110f8e008c36a404186da116c13e8235025e025c0f88041133206545ba834680bf00b400b81d90f96017c04980b701e602cc45e805b00c604e409140b3877a2f52049c3bd12c5017e02f84670309017e02f80b304fa11b405a845d00be04bc049846b03e207b40c481b10f860b1407183cb07de15cc2bb857b0ab6044421588d68247048c45f4007800e08ea070c00701c1031600380c482fb001c0be4147800e051a0e4c007162d01ee003807a809b001c026419f800e067a0ddc0070839068e0038b02831b001c5d9418b800e085a0bfc007176105e60038a6482eb001c5cf4171800e25d20b1c007172105460038988829f001c5ab4145800e2e0209fc007163904de0038a0a8267001c322412f800e0862096c007173103e6003821a81ef001c57a40b5800e02d201ac0070069038e46a80ad11d5018e3a2812d0e9100b63e287af01f2005c0ec802d11d21d4c4708063046a04bc07180f7037a09e2097c28902a100b63e5844501f2022c00b81d9025e1b5402d802c825f03e4388402d82b603d4562802c825b02b43a840f98fa2005c10287cb01f20dc445e82df03b204b43e182c500b62ba414384c512720d7c468412d840a017c18e87c3058a048c1af8ae102532d943e7412391be02b4468405f80da09f411a827f0246017c24b40f98896111446140f7887e111447640f3826e1cfc145882e81c71134222884281870a0c52440b7889a074a059c44b087e2302045c3b307561d2a01fc4a90179005e00b8a850f8a04cc00b803f028a07643d1812f0b1211ac3e3813f0f5e022c46e8867061a1d3a045c37b00b60f2c388811f0116218c04886ea811708c4251849304e9005e01f814500b602cc00b8881119220e409688c715d6119c46681b30185005e0a2814f02661d6c0ec803f028a022c059817101ee02dc071837b02c6005a071c37b01c6016c39485eb089a019c2c989390e5e0fa409440b781c620f43a680b70886119c47340b78d02019c43284a1046219fc33e837b0646016c05b89390b1a03e407982af040611ac472417180b6195c4438883111a209c1d2844d16f21ce41458067143221720a7c8d311b2102c23588d481ef1d5437e809111c5005e02d8016816700fc0a2808b000e184c2338bb1015e2f6c04b81c902ee0a72045c145011602cc464408b828a00fc0a780f702661d6c03281d900b6022c46988a5107623443a4844d0273057c60d408b83b204e4045816388ce054a09cc8a711b604e43a64133807e2de40a240f7829e051401f81330396076402d8963025e0e842338163114a234407b88d702be05a621f8c1a82c7076422d8af1011610fc46f8751115204e608f82fe81170dec097845b15e2016c0b188ad0eaa238c08f83171272169c25a8355057a157c280839f011604e20b1c12f06f6102c02d845b15e207d4235874e8267234c46d845b15e204cc3a64153889a10fc420414f807e051444688771106221422d8af10e72053c378415180b62f5a0a7c15f074a03d45db8634828b02f454287c5017a00fc0ec87a3025e12a40a282650fa2016c4b9814f15d21f1c3d78795041e0e941468af6829f016c46988a7107a21941d2828d045905163e38af3027e05143a988e101221bea0a2c37b15e604bc02d844503ea1c4209fc74d11b604ce04886f8825f0a04032828515e61cfa096c283050a20e4579874681ef20ec57987488117022c189834680df118c04c81ee807f04b454287c3007e076407b88c51192119c466806f1102228c18a828108960e9c02d86f7118e05842d3897d0b5e157c138826c81ef00fc0ec812f08ce04cc3e382c5089602b407b88a88267220c056888a825f11ac44388a711a60ec4472846711ce0f3c18a84410502016c4eb412d807e04662358118825308c4250857482331f2c07d811788161f3207bc281127102ce467840b00df11ac465403f8f861f1c037803f0f8a02b618a82c5022215642be8428807f00fc3e7406f807e02f43d181d91192239c03788d306f62bba037c0070d020a044ff88a680cf001c0dd403f88de00fa032c283050220ba02fc00707c5016e25687c68087001c16c403f81961f4201ecb15078d00560038103173500260a98956800f001c004826909520026315860b05ea16fc30c838f0c2200242ff887d0b32155425085b7007a0eac033806500b624442948119022625c44bd8977002a0d440ff8a72807b128425386148073123c26b4025832e1184327401982d60aa200bc28503e9005615a801505660dfa004cb2d000f16fc00c80f70c0e00943058129015a18640b78161000e0d541c7800901e2005c1e3856b176e166c10e869a802f0eac3084009954a01942e5898e800f181c30c8161015a05bc00c812900ca001c552898e800f00fc303861902c202b40b780f7002e045400385090a1614e4266803900122ac455789fb17260ce4559400980be005c0378009007a005451a824b152500561a882ea800f03dc08a860b071e181c30c8161015a05bc00c805f002e02cc08b8015000e05c40218a3904962a5208bc0190c3202b40b7860702c200fc305838f01ee0454059805f025a04bc1258117147104be54a811786a2100c305838f004a04a400b81a3022e1a6a096c0190c3202b40b7860702c2182c1c780f7022a02cc0128129007a) (ReplayFast.packedGroup 6 0x102c3d4411984760462115c7b908161eea10ecb090ff5040e12682530206058a0f3c01504a1054e00a8163049d04c6098828705022062098c85b0506206a094c129103a10fc40f4129888611344384119850e1c22071c72b0e5900be11b802e81bb019c3cb409f8ebe046448b4043845607d40218153045604c40c28017084a0e8404f825b093209843e187cf01ba1e0c3d1812903660a0c4be40dd8942016c41f80c31111027e1dd8425002d022e11880dc8087054c021809f045604c438882610f9e12843c1828b03c9010e033822b0262054c136808b01c6127c021805b0f061c443e7828b0439038e021805b10ce079c0718a1882a708ac098815304fe09b421283b9045609d4547427f845604c40a983bb04fd04c603384a50002117403f81970322009460688f7092a0f5c5e38057006a2854098826a852312bc255889881170edc22d82d7027a23dc080808a82a7104c11581530f160a2c38e41538522128411581528523104c115829081e7128407941e589322c3c0f2859882a7104c0a9880d0f161c74255868e8523019c3cd427f884a01fa13ac41302a620343ed82550fe909b603f822b8456005c1e9806701cd0986033879484b7096c41b84411081096e221844f118108ae12d8c0f030a11ac20d824104b61a841e9822b108e019c3ce88010fbe1e343d583ad04bf0a0c50c425d859e08dc01a425b88d6106c20c8808815302a45a8425792fe0c844d0409d81a60272053c235014e2cd2121c3b307561dba120c4af0956226a11ec23d11da110c421423d887a1124420423b85160a243c0422d850606cc1978491180d086e14282830e1107e61408287105107de23580bc83bf019c3cc41d988c2065c1ff41cf83be0ba20d4c3f3092d05f61668c16828b0c6c5b6413983ee103c0fc406780ce05145fb8139071e07d209cc067028a2fdc0008459156a05f409c81cf151504e616e83f3027105f65fb81cf178105160008067028a05f411681cb046607640d4420b850e0a043bf41f7843607da0a2c0010d4208b40be80670a7e082c16a82c9028a06a2105c06707f6125429f81a9841611d20bec0670d421164236822d0002052c24381a9000205f4130422d97ee019a077c12701dd082e1058260843308642078b951025086610c893f08822422115c2d7182d08762218a48843710f42248850843310f42238906842f085c48d83ad11e5085e1d588fc842b04441bf83b111f1081e3f4840f0fd9080e00083fb0146070e1eb81c283ff07fc20787fd07561fa20ffc913100107e6573878c83ef24fc221885283eb07d425282fb0fa107d620d8413101d07b63d282830f0d038601a80e083cf23ac221883e81172ad4000808a83cb12ac299877115a1077e14883fe83b30f545a541d7800204cc0c683f6839f12540e741bb800206340dd8a8a83a7012c5b083fe839f0f645b88260839703dc1eb8bf483870f6401a415786da02d20a9c4130ff904c6052833b084902de418828310f101a6419828310f5019e03480b700fe019c000846708da052c0c28117800204c2034c069016e019c23381170dbe1fec03f87a70f72201440384af02c20a0424f89af041a1abc0ab41178932102c58487a90dc21eec4068161087e070c08b8152838701fc22d86af041a2bc401d41578fb20eb42208a4882a70a042578c1a8263117409784868077129424c840b161200ec3d4890b0f7501b60ab8131050a0a2c412406980ce098c034806c822f102c58483ad0fb501fe120811704821f2a036c263179e01fc26f806d0335052e1b780b4806b041c01a41318512055a05bc46b00cd022e003838c80db08f412d4067894a2fbc0a58067082a129403680bd10021efc39086e501160e3c3f6408b875e03d4098406d894a019c20a8499000202f440087bf071e1fb411986e502c2022c244846f016e2f744098251087e054c14082870f561e34036818f02f1054e1d58c1a8117019c20a808b0dc903ce2558a48806b040401a406780ce1fea05bc233000202ce03d84968117058429440679012022c2528001017a2fb405980670f7102ce36f8233093200040b0846f17ba03cc40384ab01660a0414387a70f122f6403681b902f102ce1c787e707560f0c299847d10a9022e3fd88090e362fb405982630f7202dc237808a816707dc059414b8002019a059c4a5017a0004033838f016504e60a28496824711bc5f740b38fce02cc2378bec82331d7c1d9876a816702cc38d80f3112e24c449480910dfd03ce21e880681671fec38d808b112e1cec2578ac901ea1bfa045c08b0956201a045c0b30f71010e04580430e8d038e3a7828b107d010e04583af118d005e00b8119008503760d98980816f11ec23c821481670ebc0af84990512097418b853108fa0a7a04fc09f076a0ebc45f409f8e960eb43a24053829a014c0f3400980122574192832b12b50196095814a80bf04ac04f4043817a005e1c88016805b019443b8287104d008e1a189dc802f005c0118043002e008c13e80bd00be119c0bf80f9054e0374052802d10ad024e5d4823504fa03e4153846702d6037405780a5174e070c017c02f04a1018e09280d900ee2f1202fc27d01f209f4020ca0f02fd00b609282430bf1008e3e287af002e00b4236827d00be081405a804101e6005c13e846d016a0104102808b03b2)) (q (ReplayFast.packedGroup 6 0xfc424b40ef896e0fdc077818c806b037c09d826901460fec1ec83d7006a0e5a06fc269017a004c06f82df070a067206fc1910026120c06f413d848a06a207cc013027609a407c80bc81e305c440a408f8eba0e5a009c01301e2092c134808f027a0e5a047c269002602f409d845b0392121a009c269072e023c153816b0b56004c0f282e908e9079600980f1054e05ac2d5808f03ca029423a401381e20a9c2d58245155607b4009819083db2aac2d581e593fa0642047c0f1048a023c1ea849683c70ca41cc8a3e811f03c4122808f04d200aa0efc371032107261b6817e81e309a40e4813b072e077c026c04d01e1077e134802b04d207da0e6c1cd06b60d843ef41cd90020d743eb41c984d20e5c08386c516aa091c09d81c9018a00aa06bc0d7054d070e1dc83bb05bd06963ae82e2818b028c08380c4833709f40ea413584fa04d20bdc3b70699015602a817b092e001c1eb819a826b1a1433986570c6617ac09a867882d702bc0b5419f88be0b34525417d86e205f407541918152005a09dc26304fa04ea06fc0df06e9009e1c482cb004d05f6055837882eb117c5bf41718fc20c543fc4151854a266c1544121959a1ef202bca6b032e015c129406f824201bc1008552829f021c04181ee821f047c08740f194020e3416e814e81d703ac07b80f0828f276c0cb8045178e125411b81330051009e013824e807300e4127413f81ca04e633385bd059e027a09bc1ef136207c2098c2cf02c503965a9810501ca199a094c45d015e08842a981ea82330f9424b40fb978a154a070c9db08c20fe424a8ac102e902c652180b1038604f203fc9db08c22ad40c883ff05ba0382015c07f01f5007e015801e81e303ac09b40818102199a075c3d702f902e624c80b881670ebc5df401f803e051a04fc1710205015e02b80ea810316f40a8406780ae0b9a009c0131089010e1bc834680730ac4013c237006a02040b1401b8086009c00d8039016604a4230819707f20ffc24a82bd05a62f1c07880670232027c103406780ce103c3cd87e9013f128404f41298072303c059c01b004e02cc08b8283025206143d54129804e02cc00d81170506103c0c287a88167019c021803901da006c2598185016607b4098887d0b3215540948193157607cc12841318f220a0c3be41298072019c06e40b3933e0f4c00082d30d66080c25b8193071a02cc01a41178f1a103c3c540b3863a0aea04fc4b3132900e601380390232027c01cc027094a2fbc0218027003600e4400887d0b3204a403380ed0002129408b80b30e41045e08b86e48253019c25084990f560a0c3c6838f0fda1fdc07685550d720dec07881a504a20f240c78abe8073105436f87fb0086019c00084a501da00e43d381170e3602ce0c280b31642068a059c26b0166093a08bc87d0b3e15b458c4039882a21f42cc838f0fce1fcc03380ed094212641bd81a50792125a00dc1170036103c01c806700d21e6a08bc0390036027e20a81de807300e400d8415013e1fec1d187f2813f00e4250801b082a304c403403980ce00e4034c3d301cd00e600d840f101a12ac021802700721ff4250806914920b4c1d78667026100e621e880d133e04a200dc043071e006c01380390fda04640cf84a1095620041d5887d013e292421d8773027e02641a7837b1251027e0cf84ab004e046425083870bde1f7a01cc0270086027c4cf8217004e00e4607818504822924013824100ce126424584a110e62084604885e81e7078c117409f804e04640cf84a1095600e4034c1ff1491006e03481170072009c033809f00361ccc07987768037045c01c802700ce006c436886b10e61bb425580f5159100e601380430072086409c819702c900e64cf8c0f108d006e2508027013e006c10386e510fa03d452480390b31006e2508027013e045c021899f181e073443e81e514921664491848f0aaa006a0e6c4a1004e07943814117804e1c8408b80270232067c25584a110020ebc524838704261dca08bc027022e1c843f686e5004e046425080f5004e21f44cb85990aaa0e041c1848f14920fac4944117804e045a0cfc027102504fe013843f102504c6390840f0e39027e01380430eae04c408b899f082a027a098c117081e04c41d583b30ed904c648c83af0ec104a621e87dc8233019c3ce411784861d8c1d7891a81c7064406ec5351439024e1b78092804f009c021809306de045a06cc17f02ce04fa013c02700d30e3c021403b81b209ea013c02708b200ec034804300ce1294000826b04c2193c1278ac1032603fc0dd403b8086009c01d80b7877a1092049c00102fd01a60138043000207f40bf403b86d6059416881cd0d5e14541eb80e8804f11ac0c2809300d200ec3ac88ef00ce009c06e84a1026100ee5bc803a80d300ec000817f02ce067a013cb0f0b32292401381f9016d009e20580690502009c4154093895e12ac44a8290807711ac10e834b00761d64094823b012608ac08c80e3091212ac38f87eb02be14a2094c4af0436038e03380dd94921234250849f10d2037451e886e8077010c22d836b12a200ec03182e48077010c357820d08d608741a58067047609b4036822b0076038c4d98128807708ac11d84af043a019c24c8a490076242c250873084db1abc00080f884c3125411b823904b704cc545423b8f4e) (ReplayFast.packedGroup 6 0x10c01f80270f8202e4487808d009a0584401403f87ba039a01ac0110016004c00d826b008600be04f803301b900ae0768b0480172fbc0088013003609ac012802b0776298404f819f0312002a015c013002209ac09c801b004a2134045401388ce11bc5f78011002600ac021826b07aa114c012809f005e036c01980310042044a017c135006a027a015cbef002209ac60a8453013e00cc018802103ae07d2009c26b027e199c22b83c48023004c235801300222e840088005002605fc11186af002600440bf8223000a0dbc5b5802b03fa0ef44b187590116004c008817f044600141b78b6b00350046015803f0782006c05580110fde1eb403e809b00ae202c01787690e6a1de41bd8231094610fc2e2406d9096022a01fc467002500ae03580130eba05b41358013024e119c00d83c1063a02ac401802b004a202c041806d007e2fcc4fa406d90fe223c39e8893113a057c07b402b8036200c05583c104d6049c070884b005600fe391816d007e29bc5508945023e09c417688b28057006c3d6401380560014009838f08de01b2009c02b000a0e3c5f7801300db006c39187ad005f1fbc40186e701221fe2009c02b000a004c168822907aa04d403880350332058c24b4013805e02f405c806d00fe004c05986e680cf019c1b2825080ff04f403f406d887601b205ec06b005501fe0178bee80fb24b438089210eea024449a402f805600bc06e806b00fa0ef425c8a87087601fc045c0c510221e7c3d688150fde1fe4078878f09460f3c24e837b011500be0c9806b005d01fe015806b003601f6229806d877a12e2035c38f000900ae035802b08de006c40b406b80da01ac015846f01d6031405587ad00fa02e400884b50a46043a03ec38f017901ae036802b01c601aa036c13d005700ac5f78057032e01fa015c02b0036205c015801b00d500ae0158817005601ae113878f10061e7c3d6872300d61f04224828d075e057c4a68224805700ac24c806d0f7e1eac400879d0e4212bc14682ed00fa0402015c11700561d6a03ec10317dd00ae1c7807d0055045e03681170892050425784990b26166c207887d0f3501f61ea8c1500fa0a4a0a1c7ab0283103c3d4410f8f3e1c8c3e0810f0ff104f6237801a82770f341e7880480af09ac02b4135832e14fa01fc15f007d04c62338bee8167200c3f087ad0e460d7c05940cd88a603340d5410182021e3422787de8227075c3a0400b8016205a083c18d04b5026e00d83c1102a1f043c78011088620543f7879f0f5a06cc24e809a82070c140fa400b902a20443c787ad00d6002a080c449088e1e1207cc20917d503de18a8aa6815702ac3a1828510fd03ae49d843f1279039622f849502c60b6c1fe40e188ce071204dc0ab03d2169a04bc03911ea22dc43088b9115e22c443f88b3058a0f2c251823106f60a3a026c04d0b5e025c04d400393ce288400140df8a7e03840c240d9942e2a0206bc00312aa04544e840cf92be0c0432640c792c611740a181f0818b12bc255889c811b1bcc38386e90dde1bd4046870481570a24140873c812f12d42d7853103ba20b41468822811f25945168987022a293a044c11312f101f603e849681072414486403f8dea00fc3a14073850214cc25a852b0a460a6202ac35f021100260f18009022a01ca026c0550099020604089a306022b6a040c30705f2269203ec2dd02610156141828710fd01364168281106900d61f080c70069010e29386ac808310d40e3403f82ba056c45a4039895a12bc449403586321152009c77b124a24bc44f8707012224da003c04904a10016002807901aa035a002c0050026001c01c80350272065c2308253072e12e40a088fa8073184c06c4035802600fa013c103031e06540a94007802612a40038005002604e41cb40078026001c2548396800f001400980e4800b004c2548397000e084c0024019810602240558042800f01f41cb80050026288c01c8005144604040758013000a0edc5be8019002e09240808035004e015424b800708c60ae41bc809702f500d601380a88033004c2a580b10452005c0138151015100160028267072e00d41b88005179e2f4c00c8101002e072c0cb8c150269001600984a90009006607780a8800b0e5c0098005176a08a41298035049e08e40268019002d001601a80050026041c0808041004a30040c68497049209740624041806a03bc0ef401986e2095a002c397006a0dc4009801904a601040cb8017039a0012020c013049e08e4129819b0082013607b8ab5096e280200cc01300320134124803502020e2406281de809b00d41b88013049a01340cb80ce803302ac00c404d80260934080819b00a901064fe81de806b00d410f807d006a088c10f819b02fd00d61518013806a004c2d98269006a004c1dd8b7d017900d60098035009a010404083f51715014e0cb80e0806b00d41508013009a070c16f84b9020a014a01ac04d006a04f401a801304d202041cb404d8026199c020c269072d00d613480bd002604ec020401384d200d4009804d011e03e41a28396811f0cdc19a404d867a2842009c03504d2004c0ba83968027064401a801304d2023c1524035806a037c09e803501de037c09d8269009a0e5a077c389160100d606f81d90026037c1498035032621645d4813b048a066412580ef0972))) (q (q (ReplayFast.packedGroup 6 0x1b6424e80430116129436e86cb00ba024c04a86e3095601c436982ad0512306a04ac3d50a7e091424b409380e610f422486e3026a1b32048c26900b901fe0458393008a00a436b86dd0db2096436d4073808a1b6404586dd004e0e4c01484670dc601cc36b82550db501ce045802700e202442e0846d072611640e9802916f20ab40ab807c80e32a1404540638b6600f202dc44708921b5c57986cc808b0e44045403d82da0ab40364027900200cc40b805b0f3a018c3df80710fa200f439083af0512057c372816d004e0e443f6849d01ea250c60d811b0a5e0a6c14687ab0fee143408e82fe804f00cc40b839100c61b9401e8027008900f6019881707221b9403887d110021fb424e804300c61efc02d879d02c200f43d582050fbe2d6415f85690aaa04443fb403d895e0a0414685af007a10ec57881cc80e300cc1c9881680c700cc542881680b700cc2c4881680ab0bd40314039895600e2014c017002700143d780130016183402d83910f8a01c404387d10daa00a43c184490b661f2402a87c28053002c0098071034e1e5430680870fa200ac1c887c5000a1ebc03f805b15e6118401487c30762111c03980a70f4501c603a80050f5e065c3c1828700160e443e2807f04ca1b543ca80710f9a1f24021816101261f4422c855d0f8e0dec08882bd05261f3c0c284430ca208c43d14093800a1ebc143807f00b6112460d407f8016127404b4013800a1c443e483af002e025402d87af05121b540b680990fa2004c29f80b118161f3c3e282bd087a024a009c7d10f92057c14483af00b61f0c1b8835f088e2524009853300fd026636a87c90e221ebc0af8289075e005c005809508b20ffc2ae82bd1202025e1c887c480ff161c03f4095812a01d41228017032e125c3c183d508861f3a04ac711000a1ebc144800b00b602541c887c90f8a010c24e8c1a812b00143d7815b0da901c61e9805b012a14fc55b8ab9181a08f422f87d10f061f0c1c887c90f8a1b541af810900e102561e984730b76101a049c0f502a9017625486e6809f052402780d300b902460d78b2b05d102360d28a1e80bb0d0c02e8bd0811700cc373408780562f02041c589001501fe1e1829708fd01f603e830105fa264203ecab10612263a03ac4a90015014602887b880d7012c035404181da094201ac161183500be03e8ad708a206fc01a815900b201d4043802e806b01d456b829302ee021c01a804080fb05dc03f4079852e01b603682f9060e263a03ac07900ea00140bb80a100fa01fe0e08469177501f65b5818480f301d400280a100f22eec228810c80f306145bc8451175501d60578467174d01c600287ae80df1ecc3dc87b10f7a02b43da406d955a0c044c6406b8092011c03c8bc504a203545a0406980c6005a033c6cb07661b62032c49b093a1f9a031c0c90196203a030c0af06e5015e024804b16c2028a029c71f0e1a1c5c384871314361c2a028c789041e2022026c6e50d9a083c36940038006257c17b80c114f203044f68a26808307142198041174501163f687f70e421efc5e587aa8087010c42787e480870e8c3f1403f830627d201cc49d045900de0318126806b0b54164817880671294005402b892a0f5c1ec81e680371b8c36686e10dca00dc368400f82562962005c00f001608cc24b81810035003e007800a804b0adc033401b80ea2dc2005c00b1752002c00d827d004a06dc05a802b0316283a015c0250036002c13e81b7005606e411a8015020a0e5c15b849707ae2f7448a81e117de00be0a58adc8057002c00d823504fa2ed413582790412068c2fc401b801608d413c801b0016009e11a803a803700940058bc503b606245da8235178e06dc0de81b104fa09ac14a800504f60a9c08e8125016a03540968119092e11ac1e48311071e0af400d812101d610ac2c0856f07de24cc4958561123d0096005823504f2002c11a827704f5004e14482ec802302a41888016801b03941668c0a8017002c008800d15e607540098473016a131c0b38095025603fc1be4013802200345bc85b317dd0036013846b0022002c012800d0026014c03580390f5a1fbc40588150fc21fe41bd88ff058a0c54015821500c215642be89a904de28f2015c2c51006151c2c140278022002c0128053000a2fbc04980a4802711bc008800b004a04c44ed8c0f019a004a012c027001601ac0068024804f0034013800b00d601a4036402788ce048c0058005052614fc16480f90289009647f80390f5a1f843f787f90f1e202c1bd828314790036008800d077616d400d402180a203ca006c13d001a119c00d400d97da04f400d8011001608a403580cd001a004e1ea8005004a01140cb814700e2091c0c38132801b23bc2338101001a12bc009878b04be1e6a009c00d08ce0404477849f081e12bc061878c801b119c0a1400b801611ac00980110036002c5bc802104d600341e080970f5a0a0405c88f510221e7c3f087ef0ff2205409d84a304620dec11f4021802209ac005800d0026006c021809f006600c40108107072d0036108813e8017004c1e08011003609ac005802b006a0eec01780b9008600340268099004e00c45ee803f00c90136075808d10061f040b0804c807f0924037402f80220eec135899f08be2a0c01740358022002c015801300360f0413588f5006a) (ReplayFast.packedGroup 5 0x11641ff8a07150a05b40128165002600b6156807c804b11641ff839301dd0076004845907fe003c0008487061611b400e8bc502ae03ba00ec00b00ea0994004845907fe121c1858ab9035a281c009846d0d4e109c2d8800117820f645698a85001e05b4093815701de033c029400f8012003c0008086801f00b400e8451030a002c1c8800f072601aa007c009096e2de4005800f04a2009407f83930256005c05485ab009d003e0058075048e08e425b8a85001d00b60058467003a06141e08b790eb212e41dc83a1150a0014032806f041600d401687d6803b002400e80c70442002422e814f02fd0076005800908ba053c0438b7917162f141288467046e00fc094813703d6011c2418393003900b63f287f10ff602b43ff401d80162a140b78017000a0b7c00e802181fa011200ec0d906120c0c04489688013002c03a8a85049600745bc8033006e012c1c88009090616ac0108467032e005c0408005011e01e40374021801200dc00e8b7900ea0dcc06985ab0496008403b84670175008600e802f001601d41258009006e2de4132837301a616ac0a684b700c216ec2418a85009600cc23389a7030a0014047801300da020414b87930f7a1ec43c087b514361e82004c00b003a01d401b839100862a14025803304962de401880a9041a0084002801708b2065c23389a7030a00b400488bf03a22282019c01d16f201d4122800b056e0e4c019401d80ea091400e82b700b200dc0d4808c806701641c882e0803b0074019809d06822df2019c01d008e145401b803181520ba400b401d801600cc0268395003a00cc018804c806f0e4c00540318016119c1ca8125006200dc25c80e9077900de22c845d006d01360058075048a012c1c8801d08ce02a44cc8017068e02da00ec08508da055c09283bd003a258c2128b4c8067002c1c98032808b294c4c68115146500ce02580330073002c542803c806701d4122824b002e11640c9819907ee0bc40dd40058066009c00d86df082a1b9c54286d3082e00a4002807f088a126c1028af30b120e54368804d0d9e010c6084033801600cc23586e08067006c36f840d072600a2002c00b00660114033800500361b7c24d8a8508ce1b8c36e82ad095605a2019c00b094a0244156801b0dbe00140228067004e1b74222849b0066306c255846f0dc500ce013801b0dbe1024370400580661b9c1c980050da60a24365800b07221b64014801b0dbe103420b86e1004e2de423286d70dba1b6c12a86e2803701fc02e8b8700fe017457986cd00e6016c22f8477008a1b6424e8043084212ac0c286d1050616542be801b13a60af401c405d808a)) (q (ReplayFast.packedGroup 4 0x444cd82a5000900761b882050079006e005807504d2000c122824b178e089c00782930096125c1e98475015e05bc002c08f0009003e03a800b0722003c12281a917cd003e0058075140e0e44134800f056e094427e810b08be16cc25c833b002705b40168028801f020c03a8009140e000c24a8247047208d40958069001601d41348003181a0fe411384b714b200140b6808e8013002c1c880ed17ba2aac50f81b50081000e2358003006e002c03a839100260024123810b005d00260058a85008e0e4400d8013001e002425c801d06822cf200ec047004100260058a850722004c007845b0041000e005807504ca06b41c88a85001e05b400d84670026002400e8b7d006e005c16f831d004a0714093802f00420c3c001805280430b7c0b68005055a0082017c013002e002c0078a85009200f2012c23500762f1200ec00b0726004c00b800b096e0e44542800f02da0ef4236801d090602fc016401d890e00040ab401b88ce002422e8963029e11b4097845d090e07c40f5864101f5004e007800908b2004c0e78013001211640a7812e8027002c03a800908b20ffc5038265157206b45e083d9150a003c3538477094a2b4c00e8bbd090605fc068801302da0f9c00d82ad01ae01f420f82730af226144c1898f164e07ec0b981a08027) (q (ReplayFast.packedGroup 3 0x5f425b805f002500260418075000e091c020800300d1001e0418003002a005c003800900a9001e00a800f0006001c0358251002203fc1b8899b0256008c5784007802a005c0038038802b01d400582690006015c00d8075001609a41c882b70002094400f8057002a13f4009845f1421003e11a8bc5001e037c01d400f978a012403a823500160e441348003002e042c00e80a8800b020c0018005002e00640768054800b0014007800b00ea09a400180570037302c1fd800106e200ac0094019800a001c00b8005001e01d40058269000600441b88019092e0944013803d00f6032a002c00f00ea000c125804b0036) (ReplayFast.packedGroup 2 0x2c1c9800b00ea0e441348003000a0004122804b000e005c5f3801106e20024579803c8013002c134800300a2105c013400780ea0004122804b001609a400181a9005202a40318370800301d400582690006003c0038495048e08e4000800900ae00341fd83f9181a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17420 : (runProg 6 (evenMask 217) (s17420,get4 s17420 0) p17420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h107 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u105 := (R u111 (R u108 (R u107 Z2216 107) 108) 111)
  have u99 := (R u111 (R u108 (R u107 Z2220 107) 108) 111)
  have u75 := (R u111 (R u108 (R u107 Z2222 107) 108) 111)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s17420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1158 71),(R Z6973 u95 95),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2613,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5522,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 Z1504 62),(R Z7322 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u119 Z2908 119),Z4492⟩,⟨⟨(R u90 Z476 90),Z5739,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u52 Z1828 52),Z3458,(R Z4896 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6772 u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2159 u44 44),Z3805,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z5219,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1224,Z7060,Z1224,Z1224⟩,Z2719,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u7 Z306 7),Z5587,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1649,(R Z7424 u28 28),Z1649,Z1649⟩,(R u57 Z3022 57),Z4584⟩,⟨⟨Z620,Z5781,Z620,Z620⟩,(R (R Z1923 u103 103) u109 109),Z3589,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R Z6843 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2348,Z3864,(R (R Z5102 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),Z7147,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2780 62),Z4318⟩,⟨⟨(R u7 Z339 7),Z5659,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1724,(R Z7613 u99 99),Z1724,Z1724⟩,Z3322,Z4680⟩,⟨⟨Z691,Z5869,Z691,Z691⟩,Z1965,Z3649,Z4988⟩,⟨⟨Z1070,Z6890,Z1070,Z1070⟩,(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z7265 u75 75) u99 99),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,(R u126 Z2816 126),Z4400⟩,⟨⟨Z386,(R Z5690 u112 112),Z386,Z386⟩,⟨Z1760,Z7803,Z1760,Z1760⟩,Z3388,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z777,Z6733,Z777,Z777⟩,Z2047,Z3737,Z5016⟩,⟨⟨Z1109,Z6921,Z1109,Z1109⟩,(R u121 Z2550 121),(R (R Z4052 u20 20) u84 84),(R (R Z5146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5180 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z6996 u28 28),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u52 Z2667 52),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5527,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1516 62),Z7337,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2938 57),Z4516⟩,⟨⟨(R Z488 u76 76),Z5744,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u52 Z1837 52),Z3488,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6783 u28 28),Z864,Z864⟩,(R u108 Z2177 108),Z3829,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5229,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u84 84),Z7069,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R Z2740 u55 55),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u7 Z317 7),Z5594,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7448 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z4636 u109 109)⟩,⟨⟨(R Z650 u109 109),(R Z5825 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,Z1931,Z3614,Z4925⟩,⟨⟨(R Z966 u84 84),(R Z6856 u99 99),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u62 Z2358 62),Z3874,(R (R Z5110 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5265,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1322 90),(R Z7176 u75 75),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u62 Z2787 62),Z4332⟩,⟨⟨(R u7 Z343 7),Z5666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1741,(R Z7654 u95 95),Z1741,Z1741⟩,Z3341,Z4702⟩,⟨⟨(R Z702 u94 94),Z6329,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1973,Z3677,(R Z4994 u109 109)⟩,⟨⟨Z1075,(R Z6894 u99 99),Z1075,Z1075⟩,Z2507,(R Z4002 u76 76),(R (R (R Z5131 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z141,Z5468,Z141,Z141⟩,⟨(R u90 Z1433 90),(R Z7278 u75 75),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u119 Z2855 119),Z4428⟩,⟨⟨(R u65 Z418 65),Z5695,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1764,Z3415,(R Z4782 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z6740,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z2055,Z3759,(R Z5034 u109 109)⟩,⟨⟨(R Z1123 u94 94),(R Z6925 u99 99),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u52 Z2563 52),Z4074,(R (R Z5152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5185 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1203 u20 20),(R Z7038 u75 75),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u52 Z2672 52),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z269,(R Z5562 u109 109),Z269,Z269⟩,⟨(R Z1578 u63 63),Z7398,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2945 57),Z4540⟩,⟨⟨(R Z519 u43 43),(R (R Z5761 u109 109) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1867 u99 99) u116 116),Z3503,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z897,Z6788,Z897,Z897⟩,(R u108 (R u107 Z2271 107) 108),Z3837,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5241,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),(R Z7073 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u119 Z2757 119),Z4200⟩,⟨⟨(R u71 Z325 71),Z5615,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1672 1),(R Z7469 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z3191 62),(R Z4652 u112 112)⟩,⟨⟨Z654,(R Z5840 u112 112),Z654,Z654⟩,Z1951,Z3619,Z4960⟩,⟨⟨Z1023,(R Z6864 u99 99),Z1023,Z1023⟩,(R u62 Z2365 62),Z3878,(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5303,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z7192 u28 28) u75 75),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 Z2800 126),Z4348⟩,⟨⟨(R u71 Z363 71),(R (R Z5680 u109 109) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1750,(R (R Z7698 u95 95) u99 99),Z1750,Z1750⟩,Z3355,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z6714 u75 75),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1984 7),Z3696,Z4998⟩,⟨⟨Z1081,(R Z6902 u75 75),Z1081,Z1081⟩,(R u57 Z2522 57),(R (R Z4020 u76 76) u109 109),(R (R Z5135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5495,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1461,(R Z7298 u95 95),Z1461,Z1461⟩,(R u127 (R u119 Z2866 119) 127),Z4464⟩,⟨⟨Z440,(R Z5710 u112 112),Z440,Z440⟩,(R Z1790 u43 43),Z3425,(R Z4814 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6751 u75 75),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2077 u103 103) u112 112),Z3764,(R Z5040 u112 112)⟩,⟨⟨(R Z1128 u94 94),Z6934,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2593,(R Z4092 u109 109),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1212,Z7053,Z1212,Z1212⟩,(R u52 Z2680 52),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z293,Z5577,Z293,Z293⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7413 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4564 u112 112)⟩,⟨⟨Z557,(R Z5769 u112 112),Z557,Z557⟩,Z1903,Z3527,(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨(R u90 Z910 90),(R Z6822 u99 99),(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z2316 u47 47),Z3859,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5248,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7077,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2770 u125 125),(R Z4224 u109 109)⟩,⟨⟨(R u7 Z335 7),Z5645,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1704 65),(R Z7547 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4666 u112 112)⟩,⟨⟨Z676,Z5857,Z676,Z676⟩,Z1957,Z3642,Z4967⟩,⟨⟨Z1054,Z6886,Z1054,Z1054⟩,(R u126 Z2393 126),(R Z3947 u112 112),(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,(R (R Z7220 u75 75) u99 99),Z1369,Z1369⟩,(R u126 Z2809 126),Z4380⟩,⟨⟨(R u71 Z367 71),(R Z5685 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1756,(R (R Z7749 u28 28) u99 99),Z1756,Z1756⟩,Z3375,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z758,(R Z6724 u99 99),Z758,Z758⟩,Z2036,Z3712,(R Z5005 u112 112)⟩,⟨⟨Z1098,Z6917,Z1098,Z1098⟩,(R u121 Z2542 121),(R Z4030 u76 76),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5515,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z7302,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u52 Z2890 52),(R Z4484 u109 109)⟩,⟨⟨Z458,(R Z5729 u109 109),Z458,Z458⟩,(R u52 Z1821 52),Z3437,(R Z4843 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6756 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2081 u103 103) u112 112),Z3793,Z5052⟩,⟨⟨(R u7 Z1137 7),Z6940,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2608 u116 116) u122 122),Z4102,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1161 71),Z6976,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u52 Z2623 52),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5524 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1509 62),Z7332,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u119 Z2914 119),Z4494⟩,⟨⟨(R u90 Z483 90),Z5740,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u52 Z1830 52),Z3469,(R Z4898 u76 76)⟩,⟨⟨(R u65 Z854 65),Z6780,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2162 u44 44),Z3806,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z5220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1228,(R Z7061 u99 99),Z1228,Z1228⟩,Z2725,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u7 Z314 7),Z5588,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z7428,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,(R u57 Z3033 57),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z631,Z5783,Z631,Z631⟩,Z1924,Z3596,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z941 u20 20),(R Z6848 u95 95),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u62 Z2351 62),Z3866,(R (R Z5103 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5255,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1280 121),(R Z7153 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2781 62),Z4322⟩,⟨⟨(R u7 Z340 7),Z5660,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1726,(R Z7634 u95 95),Z1726,Z1726⟩,Z3326,Z4684⟩,⟨⟨Z696,Z6111,Z696,Z696⟩,Z1966,Z3651,Z4989⟩,⟨⟨Z1072,(R Z6891 u28 28),Z1072,Z1072⟩,(R (R Z2478 u47 47) u64 64),(R Z3984 u76 76),(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5447 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1421 90),(R Z7266 u75 75),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2818 126),Z4408⟩,⟨⟨Z387,(R Z5691 u112 112),Z387,Z387⟩,Z1761,Z3390,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z779,Z6735,Z779,Z779⟩,Z2048,Z3739,Z5018⟩,⟨⟨Z1114,(R Z6922 u28 28),Z1114,Z1114⟩,(R u121 Z2551 121),Z4056,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5181 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z7009 u99 99),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u52 Z2668 52),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z247,Z5528,Z247,Z247⟩,⟨(R u62 Z1520 62),Z7338,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2939 57),(R Z4524 u109 109)⟩,⟨⟨Z514,Z5747,Z514,Z514⟩,(R u108 Z1855 108),Z3489,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6784 u95 95),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2180,Z3830,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1232,Z7070,Z1232,Z1232⟩,(R Z2741 u55 55),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u71 Z318 71),Z5595,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1663 1),(R (R Z7454 u95 95) u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4642 u109 109)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5826 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z1937,Z3615,Z4931⟩,⟨⟨(R Z967 u84 84),Z6857,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u62 Z2360 62),Z3875,(R (R Z5112 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1328 90),(R (R Z7178 u28 28) u75 75),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u62 Z2789 62),(R Z4340 u109 109)⟩,⟨⟨(R u7 Z344 7),Z5667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1743,Z7661,Z1743,Z1743⟩,Z3351,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z703 u94 94),Z6331,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1974,Z3689,(R Z4995 u112 112)⟩,⟨⟨Z1076,Z6895,Z1076,Z1076⟩,(R u57 Z2509 57),(R Z4006 u76 76),(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5470,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7294,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u127 (R u119 Z2856 119) 127),Z4432⟩,⟨⟨(R u65 Z421 65),Z5698,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1787 u43 43),Z3417,(R Z4801 u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z6741 u99 99),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,Z2068,Z3760,(R Z5036 u112 112)⟩,⟨⟨(R Z1124 u94 94),Z6926,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u52 Z2572 52),Z4076,(R (R Z5153 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5187 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1205 u20 20),(R Z7042 u75 75),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u52 Z2674 52),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z287,(R Z5564 u109 109),Z287,Z287⟩,⟨(R Z1579 u63 63),(R Z7404 u99 99),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2948 57),Z4548⟩,⟨⟨Z547,(R Z5765 u109 109),Z547,Z547⟩,Z1871,Z3505,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z6808 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u108 (R u107 Z2276 107) 108),Z3840,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5242,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7074,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u119 Z2758 119),Z4208⟩,⟨⟨(R u71 Z328 71),(R Z5630 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1674 1),Z7474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z3193 62),(R Z4654 u112 112)⟩,⟨⟨Z657,(R Z5841 u112 112),Z657,Z657⟩,Z1954,Z3620,Z4963⟩,⟨⟨Z1032,Z6869,Z1032,Z1032⟩,(R u62 Z2367 62),Z3879,(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5304,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7194 u75 75),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u126 Z2803 126),Z4356⟩,⟨⟨(R u71 Z364 71),(R Z5681 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1752,(R Z7713 u99 99),Z1752,Z1752⟩,Z3357,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),Z6715,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1990 7),Z3707,Z4999⟩,⟨⟨Z1082,(R Z6909 u75 75),Z1082,Z1082⟩,(R u121 Z2535 121),(R (R Z4024 u76 76) u112 112),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5503,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1469,Z7299,Z1469,Z1469⟩,(R u127 (R u119 Z2869 119) 127),Z4472⟩,⟨⟨Z447,Z5714,Z447,Z447⟩,(R Z1791 u43 43),Z3427,(R Z4824 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6753 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2078 u103 103) u112 112),Z3775,Z5043⟩,⟨⟨Z1129,(R Z6937 u95 95),Z1129,Z1129⟩,Z2596,(R Z4094 u112 112),(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5209,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1217,Z7055,Z1217,Z1217⟩,(R u52 Z2683 52),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨Z294,Z5581,Z294,Z294⟩,⟨(R (R Z1629 u28 28) u64 64),Z7415,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u62 (R u57 Z2970 57) 62),Z4570⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5771 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1919 u103 103) u109 109),Z3545,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6832 u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2318 u47 47),Z3860,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5250 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1274 121),(R Z7132 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2772,(R Z4228 u112 112)⟩,⟨⟨(R u7 Z336 7),Z5650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1706 u99 99) u105 105),Z7572,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,Z3317,(R Z4668 u112 112)⟩,⟨⟨Z677,Z5858,Z677,Z677⟩,Z1961,Z3644,Z4976⟩,⟨⟨Z1056,Z6887,Z1056,Z1056⟩,(R u126 Z2394 126),(R Z3974 u76 76),(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5418,Z88,Z88⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z7232 u75 75),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u126 Z2812 126),Z4384⟩,⟨⟨(R u71 Z368 71),(R Z5687 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1757,(R (R Z7769 u95 95) u99 99),Z1757,Z1757⟩,Z3382,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨Z770,Z6725,Z770,Z770⟩,Z2041,Z3713,(R Z5013 u109 109)⟩,⟨⟨Z1103,Z6918,Z1103,Z1103⟩,(R u121 Z2544 121),(R Z4036 u76 76),(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5516,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z7308,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R u52 Z2891 52),(R Z4486 u112 112)⟩,⟨⟨(R Z461 u26 26),(R Z5730 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1822,Z3441,(R Z4846 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z6757 u75 75) u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2089 57),Z3799,Z5054⟩,⟨⟨(R u7 Z1141 7),Z6941,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2610 u116 116) u122 122),Z4108,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5178 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z6983 u95 95),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u119 Z2652 119),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5525 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 Z1510 62),(R Z7333 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2920,Z4500⟩,⟨⟨(R u90 Z485 90),Z5741,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1831,Z3470,(R Z4899 u76 76)⟩,⟨⟨(R u65 Z856 65),Z6781,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 Z2173 108),Z3823,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5222,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1229 u84 84),Z7062,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2726,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u7 Z315 7),(R Z5590 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z7445 u28 28),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,Z3071,(R Z4628 u109 109)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5786,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,Z1925,Z3611,Z4923⟩,⟨⟨(R Z942 u20 20),(R (R Z6849 u95 95) u99 99),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u62 Z2354 62),Z3868,(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5262,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1316 90),Z7158,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u62 Z2783 62),Z4328⟩,⟨⟨(R u7 Z341 7),(R Z5664 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1729,(R Z7646 u28 28),Z1729,Z1729⟩,Z3335,Z4688⟩,⟨⟨(R Z699 u94 94),(R Z6309 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1971,Z3663,Z4991⟩,⟨⟨Z1073,(R Z6892 u95 95),Z1073,Z1073⟩,(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z3992 u76 76),(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5448,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1424 90),(R Z7267 u75 75),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u119 Z2852 119),Z4416⟩,⟨⟨(R u1 Z389 1),Z5693,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1762,Z3412,(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨Z780,Z6737,Z780,Z780⟩,Z2051,Z3756,Z5019⟩,⟨⟨Z1115,(R Z6923 u95 95),Z1115,Z1115⟩,Z2556,Z4064,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5183 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1182,(R Z7017 u99 99),Z1182,Z1182⟩,(R u52 Z2669 52),(R (R Z4144 u20 20) u84 84)⟩,⟨⟨Z267,Z5530,Z267,Z267⟩,⟨Z1554,(R Z7357 u28 28),Z1554,Z1554⟩,(R u57 Z2940 57),(R Z4528 u112 112)⟩,⟨⟨(R Z515 u43 43),Z5748,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u108 Z1859 108),Z3498,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6785,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R (R Z2187 u105 105) u122 122),Z3833,(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5233,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1233 u84 84),Z7071,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R Z2743 u55 55),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z319 71),Z5596,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1666 1),(R Z7461 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4644 u109 109)⟩,⟨⟨Z652,(R Z5830 u109 109),Z652,Z652⟩,Z1945,Z3616,Z4933⟩,⟨⟨(R Z968 u84 84),Z6858,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u62 Z2362 62),Z3876,(R (R Z5113 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5299,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7189 u75 75),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2790 62),(R Z4342 u112 112)⟩,⟨⟨(R u71 Z361 71),Z5668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1744,(R Z7668 u99 99),Z1744,Z1744⟩,Z3352,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z6497 u95 95),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1975,Z3691,Z4996⟩,⟨⟨Z1077,Z6896,Z1077,Z1077⟩,(R u57 Z2512 57),(R Z4008 u76 76),(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5491 u112 112),Z163,Z163⟩,⟨Z1447,Z7295,Z1447,Z1447⟩,(R u127 (R u119 Z2860 119) 127),(R Z4440 u109 109)⟩,⟨⟨(R u65 Z430 65),Z5702,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1788,Z3422,(R Z4810 u76 76)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z6743,(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,Z2072,Z3762,(R Z5037 u112 112)⟩,⟨⟨(R Z1126 u94 94),Z6927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u52 Z2576 52),Z4080,(R (R Z5154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5188 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1207 u20 20),(R (R Z7043 u28 28) u75 75),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u52 Z2677 52),(R (R (R Z4158 u20 20) u84 84) u109 109)⟩,⟨⟨Z288,Z5573,Z288,Z288⟩,⟨Z1606,Z7406,Z1606,Z1606⟩,(R u121 Z2962 121),(R Z4558 u109 109)⟩,⟨⟨Z548,(R Z5766 u109 109),Z548,Z548⟩,Z1879,Z3519,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z6811 u99 99),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u108 Z2282 108),Z3841,(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5245,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7075 u99 99),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u119 Z2761 119),Z4212⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5636 u112 112),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u65 Z1692 65),(R Z7503 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u62 Z3194 62) u64 64),(R Z4656 u112 112)⟩,⟨⟨Z663,(R Z5845 u112 112),Z663,Z663⟩,Z1955,Z3632,Z4964⟩,⟨⟨Z1044,(R Z6884 u75 75),Z1044,Z1044⟩,(R u62 Z2368 62),Z3881,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5307,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R (R Z7195 u75 75) u99 99),Z1341,Z1341⟩,(R u126 Z2806 126),Z4372⟩,⟨⟨(R u71 Z365 71),(R Z5682 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1754,(R (R Z7736 u28 28) u95 95),Z1754,Z1754⟩,Z3359,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6716,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2030,Z3708,Z5000⟩,⟨⟨Z1086,(R Z6911 u75 75),Z1086,Z1086⟩,(R u121 Z2538 121),(R Z4026 u76 76),(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5506,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1470,(R Z7300 u99 99),Z1470,Z1470⟩,(R u119 (R Z2874 u103 103) 119),Z4474⟩,⟨⟨Z453,Z5715,Z453,Z453⟩,Z1818,Z3428,(R Z4836 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z6754 u28 28) u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2079 u103 103),Z3778,Z5049⟩,⟨⟨(R u7 Z1132 7),Z6938,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2605,(R Z4096 u112 112),(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1222,Z7056,Z1222,Z1222⟩,(R u52 (R Z2689 u20 20) 52),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z295,Z5582,Z295,Z295⟩,⟨(R Z1630 u64 64),(R Z7416 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u62 (R u57 Z2971 57) 62),Z4576⟩,⟨⟨Z599,(R Z5772 u112 112),Z599,Z599⟩,(R (R Z1921 u103 103) u109 109),Z3547,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z917,(R Z6840 u28 28),Z917,Z917⟩,(R Z2319 u47 47),Z3861,(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5252,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),(R Z7145 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2774 62),Z4232⟩,⟨⟨(R u7 Z337 7),Z5653,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1712,(R Z7592 u28 28),Z1712,Z1712⟩,Z3318,Z4674⟩,⟨⟨Z679,Z5860,Z679,Z679⟩,Z1962,Z3645,Z4977⟩,⟨⟨Z1058,Z6888,Z1058,Z1058⟩,(R (R Z2396 u109 109) u112 112),(R Z3976 u76 76),(R (R Z5123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5419,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z7249 u28 28) u75 75),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,(R u126 Z2813 126),(R Z4392 u109 109)⟩,⟨⟨(R u71 Z369 71),(R Z5688 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1758,(R (R Z7777 u95 95) u99 99),Z1758,Z1758⟩,Z3385,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨Z771,Z6726,Z771,Z771⟩,Z2042,Z3715,(R Z5014 u112 112)⟩,⟨⟨Z1105,Z6919,Z1105,Z1105⟩,(R u121 Z2547 121),(R Z4042 u76 76),(R (R Z5144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5518,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z7309,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R u52 Z2897 52),Z4489⟩,⟨⟨Z462,(R Z5735 u112 112),Z462,Z462⟩,(R u52 Z1824 52),Z3454,(R Z4847 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6759 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2136,Z3800,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6950 u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2611 u122 122),(R (R Z4124 u20 20) u84 84),(R (R (R Z5173 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5179 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z6995 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5526,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1515 62),(R Z7334 u95 95),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2930 u116 116) u128 128),Z4506⟩,⟨⟨(R u90 Z486 90),Z5743,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u52 Z1834 52),Z3471,(R Z4901 u76 76)⟩,⟨⟨Z859,Z6782,Z859,Z859⟩,(R u108 Z2175 108),Z3827,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5223,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1230 u84 84),Z7063,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2729,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R u7 Z316 7),Z5592,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z7447 u28 28),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4632 u109 109)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5821 u109 109) u112 112),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,Z1928,Z3613,Z4924⟩,⟨⟨(R Z964 u84 84),(R Z6851 u95 95),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u62 Z2356 62),Z3873,(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5264,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1317 90),(R Z7173 u75 75),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u62 Z2786 62),Z4330⟩,⟨⟨(R u7 Z342 7),(R Z5665 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1735,(R Z7647 u28 28),Z1735,Z1735⟩,Z3337,Z4698⟩,⟨⟨(R Z701 u94 94),(R Z6323 u99 99),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1972,Z3675,Z4992⟩,⟨⟨Z1074,Z6893,Z1074,Z1074⟩,(R (R Z2480 u44 44) u64 64),(R Z3996 u76 76),(R (R (R Z5130 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5449,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1427,(R (R Z7273 u75 75) u99 99),Z1427,Z1427⟩,(R u127 (R u119 Z2853 119) 127),Z4422⟩,⟨⟨(R u1 Z398 1),Z5694,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1763,Z3413,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z798,(R Z6738 u28 28),Z798,Z798⟩,Z2053,Z3758,(R (R Z5029 u109 109) u112 112)⟩,⟨⟨Z1118,Z6924,Z1118,Z1118⟩,Z2560,Z4068,(R (R Z5151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5184 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1197,(R Z7037 u75 75),Z1197,Z1197⟩,(R u52 Z2671 52),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z268,Z5540,Z268,Z268⟩,⟨Z1574,(R Z7378 u99 99),Z1574,Z1574⟩,(R u57 Z2943 57),Z4532⟩,⟨⟨(R Z518 u43 43),Z5750,(R Z518 u43 43),(R Z518 u43 43)⟩,(R u108 Z1862 108),Z3501,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z6786 u99 99),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u108 (R u107 Z2270 107) 108),Z3835,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5235,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u84 84),(R Z7072 u28 28),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2744,Z4196⟩,⟨⟨(R u71 Z321 71),Z5606,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1669 1),Z7463,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4650 u112 112)⟩,⟨⟨Z653,(R Z5835 u109 109),Z653,Z653⟩,Z1949,Z3618,Z4954⟩,⟨⟨Z969,(R Z6863 u99 99),Z969,Z969⟩,(R u62 Z2364 62),Z3877,(R (R Z5115 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5300,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7191 u75 75),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2792 62),(R Z4344 u112 112)⟩,⟨⟨(R u71 Z362 71),Z5670,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1746,(R Z7692 u28 28),Z1746,Z1746⟩,Z3353,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),Z6713,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1976,Z3694,Z4997⟩,⟨⟨Z1079,(R Z6901 u75 75),Z1079,Z1079⟩,(R u57 Z2518 57),(R Z4012 u76 76),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5494,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1455,(R Z7297 u28 28),Z1455,Z1455⟩,(R u127 (R u119 Z2862 119) 127),Z4448⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5709 u109 109),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,(R Z1789 u43 43),Z3424,(R Z4811 u76 76)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z6749 u75 75),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,Z2075,Z3763,(R Z5039 u112 112)⟩,⟨⟨(R Z1127 u94 94),Z6933,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2585,Z4084,(R (R Z5155 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5190 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,(R Z7048 u75 75),Z1210,Z1210⟩,(R u52 Z2678 52),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨Z289,Z5574,Z289,Z289⟩,⟨Z1614,Z7412,Z1614,Z1614⟩,(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R Z4560 u109 109)⟩,⟨⟨Z551,(R Z5768 u112 112),Z551,Z551⟩,Z1894,Z3521,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨(R u90 Z908 90),Z6813,(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R u108 (R Z2294 u76 76) 108) u112 112),Z3854,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z5247,Z35,Z35⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7076,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2764,Z4216⟩,⟨⟨Z334,Z5641,Z334,Z334⟩,⟨(R u65 Z1695 65),(R Z7513 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3207 126),(R Z4660 u112 112)⟩,⟨⟨Z675,(R Z5850 u112 112),Z675,Z675⟩,Z1956,Z3633,Z4966⟩,⟨⟨Z1051,Z6885,Z1051,Z1051⟩,(R u126 Z2391 126),(R (R Z3903 u20 20) u84 84),(R (R (R Z5120 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R (R Z7217 u28 28) u75 75),Z1358,Z1358⟩,(R u126 Z2807 126),Z4376⟩,⟨⟨(R u71 Z366 71),(R Z5683 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1755,(R (R Z7741 u28 28) u99 99),Z1755,Z1755⟩,Z3373,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),Z6723,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2035,Z3710,Z5002⟩,⟨⟨Z1088,(R Z6912 u75 75),Z1088,Z1088⟩,(R u121 Z2541 121),(R Z4028 u76 76),(R (R (R Z5141 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5509,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1490,Z7301,Z1490,Z1490⟩,Z2878,(R Z4482 u109 109)⟩,⟨⟨Z455,(R (R Z5725 u109 109) u112 112),Z455,Z455⟩,Z1819,Z3430,(R Z4839 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z6755 u75 75) u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2080 u103 103) u112 112),Z3782,Z5051⟩,⟨⟨(R u7 Z1135 7),(R Z6939 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2607 u116 116) u122 122),Z4100,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,(R Z7059 u95 95),Z1223,Z1223⟩,(R u52 (R Z2692 u20 20) 52),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z296,Z5584,Z296,Z296⟩,⟨(R (R Z1632 u28 28) u64 64),Z7418,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u57 Z3020 57),Z4582⟩,⟨⟨Z609,Z5777,Z609,Z609⟩,(R Z1922 u109 109),Z3550,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R (R Z6841 u28 28) u99 99),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2320,Z3863,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5253,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),Z7146,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2777 62),Z4240⟩,⟨⟨(R u7 Z338 7),(R Z5656 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1723,(R Z7605 u99 99),Z1723,Z1723⟩,Z3319,Z4676⟩,⟨⟨Z680,Z5863,Z680,Z680⟩,Z1963,Z3647,Z4979⟩,⟨⟨Z1064,Z6889,Z1064,Z1064⟩,(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z5124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5428,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z7252 u28 28) u75 75),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,(R u126 Z2815 126),(R Z4396 u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z5689 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1759,(R Z7798 u99 99),Z1759,Z1759⟩,Z3386,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z774,Z6732,Z774,Z774⟩,Z2044,Z3733,Z5015⟩,⟨⟨Z1108,Z6920,Z1108,Z1108⟩,(R u121 Z2548 121),(R (R Z4050 u20 20) u84 84),(R (R Z5145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5519,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7320,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2902 u55 55) u64 64),Z4491⟩,⟨⟨(R u90 Z472 90),(R Z5736 u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1825,Z3456,(R Z4891 u76 76)⟩,⟨⟨(R u65 Z851 65),Z6764,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2157 u44 44),Z3801,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6964 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4130 u20 20) u84 84),(R (R (R Z5174 u20 20) u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17420 ok17420)
