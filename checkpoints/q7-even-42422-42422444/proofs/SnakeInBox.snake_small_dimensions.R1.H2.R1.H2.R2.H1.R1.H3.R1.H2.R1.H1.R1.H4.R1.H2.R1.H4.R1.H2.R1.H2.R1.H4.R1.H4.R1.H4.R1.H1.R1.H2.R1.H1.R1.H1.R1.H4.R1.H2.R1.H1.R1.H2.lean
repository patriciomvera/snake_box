import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s21096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858847760436) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 116554004594760) (lf 11611185285) (lf 11611185285)) (lf 7449747535) (lf 3293473)) (node (node (lf 1400971) (lf 983142) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 7231790284410349322248) (lf 12819243183) (lf 12819243183)) (lf 66526963769429) (lf 3359063)) (node (node (lf 1220629) (lf 8633913994989921583156) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 7674512144379207122956) (lf 4094074909) (lf 4094074909)) (lf 1013431976446263456) (lf 11543863340)) (node (node (lf 121506572230797) (lf 112155286896694) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 7305676353091263610912) (lf 48933166964745) (lf 48933166964745)) (lf 62129454063665) (lf 123155772080156))) (node (node (node (lf 1204359) (lf 16107044918) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 954875279242330188) (lf 58827831877675) (lf 58827831877675)) (lf 53331750395977) (lf 3178801)) (node (node (lf 385041) (lf 918828887084285996) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 7305604282303086018568) (lf 864788446912544912) (lf 864788446912544912)) (lf 999920078253801626) (lf 3408231)) (node (node (lf 10256777044238822162438) (lf 1008905279020531764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144299262110) (lf 7231889365801174908940) (lf 864796144299262110) (lf 864796144299262110)) (lf 13208364209916567371846) (lf 15033491552)) (node (node (lf 4228112407) (lf 116556286296118) (lf 4228112407) (lf 4228112407)) (node (lf 58829979639883) (lf 7453376409769309945894) (lf 58829979639883) (lf 58829979639883)) (lf 13651140117477859147826) (lf 7822230220953321111580))) (node (node (node (lf 9463472261) (lf 12885884992) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1008922872817385556) (lf 26941055131661) (lf 26941055131661)) (lf 1008921229322190992) (lf 3309887)) (node (node (lf 1695879) (lf 94566053642284) (lf 1695879) (lf 1695879)) (node (lf 1482900) (lf 7305703361494888349704) (lf 1482900) (lf 1482900)) (lf 53332690001999) (lf 3408241)) (node (node (lf 118757994446996) (lf 8855392017465150701620) (lf 118757994446996) (lf 118757994446996)) (node (lf 13356277955) (lf 7305793440084505690132) (lf 13356277955) (lf 13356277955)) (lf 15839617194) (lf 105557411676167)) (node (node (lf 53330676293661) (lf 8634058113476532584506) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478226456714) (lf 972874283917967408) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3187075) (lf 8043645193033766928412))) (node (node (node (lf 1368199) (lf 14227783764) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 666609718919331852) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 120960574849172) (lf 3293515)) (node (node (lf 9731940489) (lf 1080958476622889004) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 7969930263337716285448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332287299617) (lf 3391869)) (node (node (lf 8043492070650799079562) (lf 98964100399156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 7453367393773962166294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177933) (lf 1053954472319729740)) (node (node (lf 123708011454609) (lf 954868682172563520) (lf 123708011454609) (lf 123708011454609)) (node (lf 121509793849485) (lf 8191264204709729747014) (lf 121509793849485) (lf 121509793849485)) (lf 3260687) (lf 105564659515436)))) (node (node (node (node (lf 155659) (lf 131953475846196) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 123151745466440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989319) (lf 3227943)) (node (node (lf 42333143965709) (lf 6862999537914772619308) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 5903633718300100444168) (lf 1450033) (lf 1450033)) (lf 15034163412) (lf 3359067)) (node (node (lf 12147925139) (lf 7822284277342989189172) (lf 12147925139) (lf 12147925139)) (node (lf 35738356244511) (lf 666609718046916620) (lf 35738356244511) (lf 35738356244511)) (lf 15637979301) (lf 12080734260)) (node (node (lf 990879889489084564) (lf 123151745351734) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120437257) (lf 7453376406470775062560) (lf 44535120437257) (lf 44535120437257)) (lf 132507057856721) (lf 6641602571436743295004))) (node (node (node (lf 1335435) (lf 128655343566906) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 8634085144969901506636) (lf 102815948431523) (lf 102815948431523)) (lf 101553310987325458780586000) (lf 3424565)) (node (node (lf 647215) (lf 1053936877918666796) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 7305631303900850290696) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14832853205) (lf 3359083)) (node (node (lf 10805764245) (lf 98964100153396) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 7305793435686459179020) (lf 35738356162593) (lf 35738356162593)) (lf 66527500755017) (lf 15704612970)) (node (node (lf 10805829783) (lf 1053962166686400566) (lf 10805829783) (lf 10805829783)) (node (lf 99740291233317385788735498) (lf 891803993067012134) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121032793) (lf 810733702887145500))) (node (node (node (lf 10000375941) (lf 14630469704) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 119854821228630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839167571) (lf 3162439)) (node (node (lf 7600842271574581133446) (lf 8633995055385167888428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309015) (lf 7305793433487435923464) (lf 4228309015) (lf 4228309015)) (lf 123710025195727) (lf 3391859)) (node (node (lf 1269787) (lf 1080962874132316212) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7969930269934786052116) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 119856096297014)) (node (node (lf 10805829789) (lf 954868679756546112) (lf 10805829789) (lf 10805829789)) (node (lf 44535388921925) (lf 8191246185913173721150) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 864776898415689756))) (node (node (node (lf 9740205138888510980100) (lf 15033172054) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 972886379418288198) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 3457357)) (node (node (lf 10805715081) (lf 954862082686631988) (lf 10805715081) (lf 10805715081)) (node (lf 12752216218) (lf 999873891449683976) (lf 12752216218) (lf 12752216218)) (lf 1585320401054597152) (lf 3506557)) (node (node (lf 1286173) (lf 864793387331960886) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 6125039693076896153626) (lf 113263053914246) (lf 113263053914246)) (lf 15906480301) (lf 1053958870366240852)) (node (node (lf 2885984291) (lf 8265123235300205346880) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 8560226107782356140102) (lf 121510062301325) (lf 121510062301325)) (lf 3211543) (lf 11543429164)))) (node (node (node (node (lf 548883) (lf 589878) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 119854821228616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027448519) (lf 3162411)) (node (node (lf 81000834017446539126980612) (lf 8043591158634331406380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 7453160220494521352200) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12765696389844703002650) (lf 3490139)) (node (node (lf 14295474325) (lf 864790091347263540) (lf 14295474325) (lf 14295474325)) (node (lf 11732412989545260630046) (lf 7453160222693544607756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15570862244) (lf 12483387450)) (node (node (lf 1302559) (lf 1008918473160097846) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 7453376408669798318116) (lf 57730333810761) (lf 57730333810761)) (lf 132506990739664) (lf 774704904660156444))) (node (node (node (lf 1597603) (lf 112163071557696) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1053954471044661324) (lf 129205167022243) (lf 129205167022243)) (lf 123709085573325) (lf 3277113)) (node (node (lf 1302673) (lf 837764095536480300) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 7231871349203642138632) (lf 3959840803) (lf 3959840803)) (lf 15101305037) (lf 3506539)) (node (node (lf 14563942551) (lf 8265060178308352278580) (lf 14563942551) (lf 14563942551)) (node (lf 106115624206496) (lf 7674737324360576057356) (lf 106115624206496) (lf 106115624206496)) (lf 1966313) (lf 983051)) (node (node (lf 12819095707) (lf 128650914381878) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 7305793455477668479024) (lf 129206375243971) (lf 129206375243971)) (lf 1007675) (lf 85769960472604))) (node (node (node (lf 13221666949) (lf 983112) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 8634085152666482901082) (lf 97318390292645) (lf 97318390292645)) (lf 12544308436063486623764) (lf 3293511)) (node (node (lf 3288473613) (lf 954857687056285740) (lf 3288473613) (lf 3288473613)) (node (lf 8120623157) (lf 8560172030501967134728) (lf 8120623157) (lf 8120623157)) (lf 15101321375) (lf 3408249)) (node (node (lf 102815008792731) (lf 8634058110177997701172) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867589) (lf 6125039690877872898070) (lf 14295867589) (lf 14295867589)) (lf 7584194637) (lf 9060679734)) (node (node (lf 123708011454623) (lf 7822338327135587500096) (lf 123708011454623) (lf 123708011454623)) (node (lf 12249124497688531386436) (lf 7969885260326791331908) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3227913) (lf 85769960734748))) (node (node (node (lf 79174032212100) (lf 128657491050586) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 5682227753418909384712) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3244369)) (node (node (lf 14027071633) (lf 1053941275965177908) (lf 14027071633) (lf 14027071633)) (node (lf 4362575931) (lf 6051198665889813790732) (lf 4362575931) (lf 4362575931)) (lf 123710025179297) (lf 10470088732)) (node (node (lf 33537051025429) (lf 918839882200645686) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535120453701) (lf 7305793443383040573466) (lf 44535120453701) (lf 44535120453701)) (lf 110620845065368920025317422) (lf 1053965467436007520)) (node (node (lf 11476983971) (lf 8634085138372831739968) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 936859780550099018) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195163) (lf 11543707692)))) (node (node (node (node (lf 1204357) (lf 14630469686) (lf 1204357) (lf 1204357)) (node (lf 11678310534) (lf 1080992560946430024) (lf 11678310534) (lf 11678310534)) (lf 14966972615) (lf 3375405)) (node (node (lf 7527046280383705464964) (lf 810742498980167724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 675614718278418440) (lf 106114751766673) (lf 106114751766673)) (lf 121510733373595) (lf 3440993)) (node (node (lf 7822230220957683957892) (lf 918833285130944564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575599) (lf 6272613637970259607564) (lf 12953575599) (lf 12953575599)) (lf 61029942616135) (lf 1138760)) (node (node (lf 6375612447) (lf 112158239719478) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485877828) (lf 7969849215037097885734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1007715) (lf 6862999529118679597084))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 116556286312532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 123709085556881) (lf 3506491)) (node (node (lf 1433739) (lf 8265006130714777223212) (lf 1433739) (lf 1433739)) (node (lf 4094074917) (lf 7969741112153366380552) (lf 4094074917) (lf 4094074917)) (lf 14832738461) (lf 3285391)) (node (node (lf 14563844233) (lf 954862082821095476) (lf 14563844233) (lf 14563844233)) (node (lf 12953452704) (lf 8560262104693537964044) (lf 12953452704) (lf 12953452704)) (lf 109412288176133265261609002) (lf 918833289358835764)) (node (node (lf 14966841503) (lf 864793391090106426) (lf 14966841503) (lf 14966841503)) (node (lf 129207314800843) (lf 8191246178216592326704) (lf 129207314800843) (lf 129207314800843)) (lf 1941725) (lf 837755300651417628))) (node (node (node (lf 319495) (lf 13691043916) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1053965466160939104) (lf 130304007577741) (lf 130304007577741)) (lf 119311307415701) (lf 3162443)) (node (node (lf 5435957257) (lf 8634085127377715462188) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 8191246156226359771144) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3506553)) (node (node (lf 120409073885339) (lf 8634085131775761973300) (lf 120409073885339) (lf 120409073885339)) (node (lf 954875284410613892) (lf 7453250300183650320406) (lf 954875284410613892) (lf 954875284410613892)) (lf 1941739) (lf 119856096297032)) (node (node (lf 106113677893777) (lf 8265096213702441074752) (lf 106113677893777) (lf 106113677893777)) (node (lf 121510062301387) (lf 7969930296323065118788) (lf 121510062301387) (lf 121510062301387)) (lf 3178765) (lf 1080949680529866780))) (node (node (node (lf 352267) (lf 131956428636256) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 7305541231908302716936) (lf 7449468967) (lf 7449468967)) (lf 53332287348809) (lf 3424597)) (node (node (lf 1812127763) (lf 7527109350565335220276) (lf 1812127763) (lf 1812127763)) (node (lf 4362575925) (lf 7010429357724455305228) (lf 4362575925) (lf 4362575925)) (lf 123709622460577) (lf 918820095219302428)) (node (node (lf 10478020865789331144716) (lf 1008911876090232886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933703852103) (lf 999883787054333978) (lf 48933703852103) (lf 48933703852103)) (lf 1974385) (lf 102265050841116)) (node (node (lf 11611185315) (lf 1053947873974894656) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1044953868188581976) (lf 1695823) (lf 1695823)) (lf 3522845) (lf 12080185396))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1008922871206674504) (lf 12148056197) (lf 12148056197)) (lf 5302214727) (lf 3195173)) (node (node (lf 1663115) (lf 15704457322) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 7305577260705321746440) (lf 11745452199) (lf 11745452199)) (lf 66526426865737) (lf 3424599)) (node (node (lf 46731190509587) (lf 837768494790950964) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 7969660049559096819724) (lf 4094009373) (lf 4094009373)) (lf 1013430876934635680) (lf 12080021511)) (node (node (lf 88521223348365) (lf 116553870278710) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259986953) (lf 7305703374689027883040) (lf 57729259986953) (lf 57729259986953)) (lf 13577312605488510992464) (lf 10469818396))) (node (node (node (lf 1335431) (lf 983094) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 112158239801420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62127843418185) (lf 3211569)) (node (node (lf 647185) (lf 954857684640120876) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 693629116787933192) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 120960977551514) (lf 3228009)) (node (node (lf 10256777044239291965446) (lf 98962892193844) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 7305676342096147333132) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 1106022)) (node (node (lf 6375596055) (lf 8053768246) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 7674737338654227218470) (lf 58829979607107) (lf 58829979607107)) (lf 991349) (lf 810733701679185948))) (node (node (node (lf 10000343173) (lf 13690830920) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 116556286443604) (lf 24741897609229) (lf 24741897609229)) (lf 1080978823360118928) (lf 3350935)) (node (node (lf 1433759) (lf 7822338316140471222316) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 7231979435594699227144) (lf 12148048020) (lf 12148048020)) (lf 12913153249393756454942) (lf 3457393)) (node (node (lf 118757323341960) (lf 954862085102796852) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 7674728321559367811092) (lf 13624713411) (lf 13624713411)) (lf 129758144315562) (lf 112159514787894)) (node (node (lf 10625612834976808796176) (lf 981886981401952314) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8634058123378647646346) (lf 7305793463174249873470) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195139) (lf 8265006121918684200988))) (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 936825696562053132) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 990910679573102740) (lf 3342667)) (node (node (lf 10805715085) (lf 837768490630168628) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 8560226073697495678984) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401457315920) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 8855491096656953032756) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217821735768226848774) (lf 7674728322658879438870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177901) (lf 116557292945492)) (node (node (lf 8265006124671624773776) (lf 1008911876090413120) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121510062301381) (lf 909835983762571334) (lf 121510062301381) (lf 121510062301381)) (lf 3293455) (lf 11543314476)))) (node (node (node (node (lf 286731) (lf 12080578612) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 128649974693960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731143) (lf 3260711)) (node (node (lf 24740957888517) (lf 7527082324569524437036) (lf 24740957888517) (lf 24740957888517)) (node (lf 62126769446957) (lf 6272568599774962565128) (lf 62126769446957) (lf 62126769446957)) (lf 1794139) (lf 3391835)) (node (node (lf 14295408787) (lf 864790090273521716) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893935570974) (lf 5682272791614206427148) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15906414757) (lf 1105974)) (node (node (lf 990879889489084556) (lf 128649974579254) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745221) (lf 7674737335355692335136) (lf 57730333745221) (lf 57730333745221)) (lf 132507057856689) (lf 774704901438930972))) (node (node (node (lf 1597579) (lf 131953878499386) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 1008918474770874444) (lf 129205167038635) (lf 129205167038635)) (lf 101553901283135817486237712) (lf 3522869)) (node (node (lf 81605370723245044590002182) (lf 1080958476085542956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 7674566185375712411656) (lf 3691421747) (lf 3691421747)) (lf 14832853197) (lf 3391851)) (node (node (lf 10134659209) (lf 7822338320538517733428) (lf 10134659209) (lf 10134659209)) (node (lf 4362575921) (lf 7674728317161321299980) (lf 4362575921) (lf 4362575921)) (lf 66528037642313) (lf 16107044871)) (node (node (lf 12819112095) (lf 119854821228598) (lf 12819112095) (lf 12819112095)) (node (lf 113813212455107) (lf 8560262118987189125158) (lf 113813212455107) (lf 113813212455107)) (lf 1693419988130267224) (lf 864776894657511452))) (node (node (node (lf 11074117765) (lf 835656) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 1053965465221333078) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107603027) (lf 3211591)) (node (node (lf 1187857) (lf 8855355984270085161004) (lf 1187857) (lf 1187857)) (node (lf 3691307031) (lf 7453367386077380771848) (lf 3691307031) (lf 3691307031)) (lf 15101321435) (lf 3424627)) (node (node (lf 50031738724379) (lf 98964100268084) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953832472922519257092) (lf 6051225692985136201750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194667) (lf 123154631229494)) (node (node (lf 106113677910173) (lf 105558888218688) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535388921869) (lf 8560262132181328658494) (lf 44535388921869) (lf 44535388921869)) (lf 3482023) (lf 8633995046589074866204))) (node (node (node (lf 9740205138888510980100) (lf 835670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1044953869060997208) (lf 3288719399) (lf 3288719399)) (lf 12617996333166656897094) (lf 3490125)) (node (node (lf 11879456905) (lf 981883680853508148) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 5534689831825006821388) (lf 104466155389082) (lf 104466155389082)) (lf 123710025212121) (lf 3539325)) (node (node (lf 18143888236565) (lf 981886979388424246) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356253318) (lf 7305631313796454940698) (lf 13356253318) (lf 13356253318)) (lf 62129856929895) (lf 123154631229526)) (node (node (lf 2886000675) (lf 8634058116775067467840) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 8560262136579375169606) (lf 121509793800333) (lf 121509793800333)) (lf 3227927) (lf 119858310889516)))) (node (node (node (node (lf 548899) (lf 13690830902) (lf 548899) (lf 548899)) (node (lf 95668720124038) (lf 1053965465221333064) (lf 95668720124038) (lf 95668720124038)) (lf 14966989007) (lf 3195179)) (node (node (lf 112710479126669) (lf 810742497772208172) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 7674521149379438624776) (lf 106114751783085) (lf 106114751783085)) (lf 12765696388194831515674) (lf 3277151)) (node (node (lf 12147925125) (lf 8633941016587685855284) (lf 12147925125) (lf 12147925125)) (node (lf 106115691405487) (lf 7674521151578461880332) (lf 106115691405487) (lf 106115691405487)) (lf 15839297700) (lf 12886007872)) (node (node (lf 2214846491) (lf 112157031759926) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 7969930278730879074340) (lf 48933703852041) (lf 48933703852041)) (lf 132506990739632) (lf 8633850931400998748188))) (node (node (node (lf 7158066364012550996100) (lf 116561118134336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1080976068808933452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 132505178595533) (lf 3309881)) (node (node (lf 1433745) (lf 8633913990591875072044) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 7305658325498614562824) (lf 3959840787) (lf 3959840787)) (lf 15101304989) (lf 3162479)) (node (node (lf 14563860617) (lf 8633995059783214399540) (lf 14563860617) (lf 14563860617)) (node (lf 12953567408) (lf 7674755338759085572108) (lf 12953567408) (lf 12953567408)) (lf 1925227) (lf 1138808)) (node (node (lf 14966579355) (lf 131949449314358) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 7969876242132420296752) (lf 129207314784459) (lf 129207314784459)) (lf 1007725) (lf 7084387479601361141788))) (node (node (node (lf 13221798021) (lf 116561923440716) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1008926171352268890) (lf 130304007577771) (lf 130304007577771)) (lf 12544308434414017740820) (lf 3342663)) (node (node (lf 5435957261) (lf 94566053756972) (lf 5435957261) (lf 5435957261)) (node (lf 8120705079) (lf 7453376393276635529224) (lf 8120705079) (lf 8120705079)) (lf 14967070927) (lf 3424633)) (node (node (lf 120407194837147) (lf 8855419039062914973748) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 6272613643467817746454) (lf 117111747289221) (lf 117111747289221)) (lf 7584194605) (lf 116557292929096)) (node (node (lf 10805813393) (lf 8265060184905422045248) (lf 10805813393) (lf 10805813393)) (node (lf 12249124497688531386380) (lf 8191246189211708604484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3260681) (lf 1008892086491807772))) (node (node (node (lf 1138699) (lf 14630715482) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 5903588682303826657288) (lf 4228243499) (lf 4228243499)) (lf 53332287348821) (lf 3342673)) (node (node (lf 14027202705) (lf 1080962874132054068) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 6124985642184786214924) (lf 4094124085) (lf 4094124085)) (lf 123710025113761) (lf 10470121500)) (node (node (lf 18143888187405) (lf 954868679756480566) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 7453376403172240179226) (lf 48933166964805) (lf 48933166964805)) (lf 13503521126143666798638) (lf 94568469331996)) (node (node (lf 93469629776035) (lf 8855446067257749012544) (lf 93469629776035) (lf 93469629776035)) (node (lf 8707854109071898132620) (lf 8560262138778398425162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3277083) (lf 12080037940)))) (node (node (node (node (lf 1335429) (lf 15033172022) (lf 1335429) (lf 1335429)) (node (lf 95668720124038) (lf 128650914381896) (lf 95668720124038) (lf 95668720124038)) (lf 999913480378728646) (lf 3391789)) (node (node (lf 7527046286980976582794) (lf 837764092583657516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607917) (lf 5903651732698609958920) (lf 132504104607917) (lf 132504104607917)) (lf 122610245001371) (lf 3490145)) (node (node (lf 1237015) (lf 954862082686779444) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 7305631306099873546252) (lf 12953575583) (lf 12953575583)) (lf 61029942616103) (lf 14228185172)) (node (node (lf 2080595991) (lf 116554004594742) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 7305793449980110340134) (lf 1663051) (lf 1663051)) (lf 1007699) (lf 7084360458003596869660))) (node (node (node (lf 4630585349) (lf 12885737536) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8634058127770183745620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 132505178579089) (lf 3522875)) (node (node (lf 1695883) (lf 864785694508711980) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 747672312316477448) (lf 3557072917) (lf 3557072917)) (lf 8265136760400524181660) (lf 3309935)) (node (node (lf 14563942537) (lf 8265096207105371308084) (lf 14563942537) (lf 14563942537)) (node (lf 4765294659) (lf 6272568606372032331796) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261412394) (lf 954862086377865268)) (node (node (lf 1318945) (lf 8634031091878768312378) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 891809490625151024) (lf 129207314768067) (lf 129207314768067)) (lf 1933532) (lf 7527136358968959959068))) (node (node (node (lf 581639) (lf 128656551526476) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1080987063925211232) (lf 130303739076749) (lf 130303739076749)) (lf 121510330671253) (lf 3195211)) (node (node (lf 3288604689) (lf 1008900882584829996) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 8560181037701221892104) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3187075)) (node (node (lf 120409073901723) (lf 8855446060660679245876) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 7969759134248457289750) (lf 1630279) (lf 1630279)) (lf 15906726093) (lf 9060532296)) (node (node (lf 123708011454621) (lf 954868680964603968) (lf 123708011454621) (lf 123708011454621)) (node (lf 130306155323595) (lf 8560226106682844512324) (lf 130306155323595) (lf 130306155323595)) (lf 3162383) (lf 98967589650476))) (node (node (node (lf 614411) (lf 15033368672) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 7453115184498247565320) (lf 7449600047) (lf 7449600047)) (lf 66526963769431) (lf 3473749)) (node (node (lf 10134659219) (lf 7822257255745224917044) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 7231790286609372577804) (lf 4362575917) (lf 4362575917)) (lf 1013431976714764496) (lf 981870490002604060)) (node (node (lf 10478020867438799912972) (lf 105559961894966) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 57729796874311) (lf 7231871362397781671968) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913489) (lf 105563585773596)) (node (node (lf 12148056227) (lf 1080969471739166784) (lf 12148056227) (lf 12148056227)) (lf 5436465227) (lf 3178785) (lf 112162266251316))))) (node (node (node (node (node (lf 286725) (lf 12080431156) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 1053958868151468104) (lf 810742502000967812) (lf 810742502000967812)) (lf 6375989323) (lf 3162407)) (node (node (lf 1155085) (lf 16107110512) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 7674512142180183867400) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3473751)) (node (node (lf 46731190509573) (lf 864790089333997620) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564735) (lf 8191020978444014092300) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 12080701492)) (node (node (lf 121506840682637) (lf 5771952182) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852101) (lf 7305793446681575456800) (lf 48933703852101) (lf 48933703852101)) (lf 13577312605488510795824) (lf 131951865233436))) (node (node (node (lf 1597575) (lf 105565599039546) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8634058123372137234508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 62128917192781) (lf 3244337)) (node (node (lf 385055) (lf 981879282806997036) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 6125039683181291503624) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122060489179290) (lf 3309929)) (node (node (lf 84023517546408279781031942) (lf 1053941275965325364) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592305) (lf 7453250294686092181516) (lf 4362592305) (lf 4362592305)) (lf 66528037642343) (lf 835595)) (node (node (lf 6375858207) (lf 1008926169741606966) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 7969885243834116915238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958549) (lf 8633886960198017777692))) (node (node (node (lf 11074084997) (lf 14227767368) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 1053958869091172436) (lf 59926403964965) (lf 59926403964965)) (lf 1080987069898670224) (lf 3547567)) (node (node (lf 1695903) (lf 8043699245025388494892) (lf 1695903) (lf 1695903)) (node (lf 12148048020) (lf 7305766411889671651336) (lf 12148048020) (lf 12148048020)) (lf 12913153249393488019486) (lf 3482023)) (node (node (lf 118757994446984) (lf 1008905279020646452) (lf 118757994446984) (lf 118757994446984)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (lf 129758144315562) (lf 116557561364534)) (node (node (lf 10625756950164884652048) (lf 1008908579166224442) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058124478159274122) (lf 7674728344649111994430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675) (lf 864776897207730204))) (node (node (node (lf 1122313) (lf 14227914836) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1044912087619141644) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 52232775721031) (lf 3391821)) (node (node (lf 11879456909) (lf 98960878780468) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 936823496666382344) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315872) (lf 3441021)) (node (node (lf 8043618171440365453450) (lf 1053941276905127988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 7674737329858134196246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941709) (lf 981901276328181844)) (node (node (lf 1335331) (lf 1080969471202082880) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 7969930297422576746566) (lf 130306155323589) (lf 130306155323589)) (lf 3326223) (lf 112161729380396)))) (node (node (node (node (lf 548875) (lf 12482723894) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 8053768264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7449862223) (lf 3309863)) (node (node (lf 42334217805837) (lf 7822230229749414133804) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 7231799291609604079624) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 52232909840411) (lf 3440987)) (node (node (lf 10537312389) (lf 8043645206227906461748) (lf 10537312389) (lf 10537312389)) (node (lf 11732417495893935505438) (lf 6272568601973985820684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15839592644) (lf 1138742)) (node (node (lf 990878240020267148) (lf 8053653558) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 8191246169420499304480) (lf 48933166948361) (lf 48933166948361)) (lf 132507057660081) (lf 6862963500321660567580))) (node (node (node (lf 1335443) (lf 12483231802) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 112158239932492) (lf 102816082649251) (lf 102816082649251)) (lf 101553901350691461298487312) (lf 3178809)) (node (node (lf 1187979) (lf 94566053494828) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 720650714552205320) (lf 3959857203) (lf 3959857203)) (lf 14832853149) (lf 3441003)) (node (node (lf 14563860629) (lf 918833285802065972) (lf 14563860629) (lf 14563860629)) (node (lf 4362477601) (lf 7969876222341210996748) (lf 4362477601) (lf 4362477601)) (lf 1621357445551800392) (lf 16107044875)) (node (node (lf 14966595743) (lf 123153356161078) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 891806192090267690) (lf 120410416455883) (lf 120410416455883)) (lf 1007723) (lf 85766739247132))) (node (node (node (lf 13221601413) (lf 15704342600) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 123153356161110) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6107619411) (lf 3227975)) (node (node (lf 1140957193) (lf 918828890037256236) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 7674728314962298044424) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195679) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 8265123228703135580212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 6125012669280108625942) (lf 13758931139) (lf 13758931139)) (lf 7315742797) (lf 128652189450294)) (node (node (lf 12953329823) (lf 1008911876090298432) (lf 12953329823) (lf 12953329823)) (node (lf 42336231399437) (lf 7453376426261984362564) (lf 42336231399437) (lf 42336231399437)) (lf 3514795) (lf 918820093944234012))) (node (node (node (lf 1188989884648439812) (lf 983126) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228259887) (lf 5460866824533992112136) (lf 4228259887) (lf 4228259887)) (lf 12617969311018801217558) (lf 3178833)) (node (node (lf 14026940553) (lf 1008905279020384308) (lf 14026940553) (lf 14026940553)) (node (lf 12550750362) (lf 5682263784414951669772) (lf 12550750362) (lf 12550750362)) (lf 123710025212113) (lf 3383707)) (node (node (lf 18143888236557) (lf 1053944574500094006) (lf 18143888236557) (lf 18143888236557)) (node (lf 13826056326) (lf 7674566195271317061658) (lf 13826056326) (lf 13826056326)) (lf 62129856929871) (lf 1008926172627337306)) (node (node (lf 11208532131) (lf 8855419045659984740416) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 999907976310145094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3277079) (lf 11543560236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 123153356161096) (lf 95668720124038) (lf 95668720124038)) (lf 13893198023) (lf 3244331)) (node (node (lf 6346382602072256233604) (lf 8633886968994110799916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 7969669054559328321544) (lf 132503030849709) (lf 132503030849709)) (lf 122610379350219) (lf 3318163)) (node (node (lf 14295670933) (lf 8855301945472603127860) (lf 14295670933) (lf 14295670933)) (node (lf 106115691405471) (lf 6272586616372495335436) (lf 106115691405471) (lf 106115691405471)) (lf 129757942939812) (lf 12885426187)) (node (node (lf 2214846487) (lf 1053954470104891446) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 7305703377987562766374) (lf 57729796874249) (lf 57729796874249)) (lf 132506990543024) (lf 774704905868115996))) (node (node (node (lf 1089541) (lf 12885606464) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008922871206690900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 132506252353743) (lf 3359035)) (node (node (lf 1695889) (lf 837764096744439852) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3244399)) (node (node (lf 10805747849) (lf 8855355988668131672116) (lf 10805747849) (lf 10805747849)) (node (lf 12953567392) (lf 909804097925365772) (lf 12953567392) (lf 12953567392)) (lf 61030076604459) (lf 94566053412871)) (node (node (lf 12819095703) (lf 7822284280641524072506) (lf 12819095703) (lf 12819095703)) (node (lf 120410416439491) (lf 7453376415266868084784) (lf 120410416439491) (lf 120410416439491)) (lf 892989) (lf 7822257242551085383708))) (node (node (node (lf 73735) (lf 13690912844) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 1053962167626055770) (lf 95119232770189) (lf 95119232770189)) (lf 12544308436063486509076) (lf 3408201)) (node (node (lf 2214731785) (lf 8634058105779951190060) (lf 2214731785) (lf 2214731785)) (node (lf 8120705077) (lf 7674737322161552801800) (lf 8120705077) (lf 8120705077)) (lf 14967070879) (lf 3449251)) (node (node (lf 102814874558611) (lf 981883682867068980) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931077) (lf 7305631311597431685142) (lf 13758931077) (lf 13758931077)) (lf 7315497005) (lf 116557561364552)) (node (node (lf 12953329821) (lf 918839885153534016) (lf 12953329821) (lf 12953329821)) (node (lf 12249124497688531337228) (lf 8560181070686570725444) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293449) (lf 85769960865820))) (node (node (node (lf 106507) (lf 15033221216) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 6124949611188743929864) (lf 7449468971) (lf 7449468971)) (lf 48934106603593) (lf 3375445)) (node (node (lf 1204243) (lf 98964100005940) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 6272559594774731063308) (lf 4094124077) (lf 4094124077)) (lf 123709890961617) (lf 810733704162213916)) (node (node (lf 10478020867438799962132) (lf 105558888153142) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 57729259987013) (lf 7674737332057157451802) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143398363182) (lf 98966515908636)) (node (node (lf 1351717) (lf 1008911877701107776) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 8560262142076933308496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3375389) (lf 102266661453876)))) (node (node (node (node (lf 1597573) (lf 835638) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 131949449314376) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 3457325)) (node (node (lf 7527046286980775231620) (lf 864785690750533676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833297) (lf 6125012661583527231496) (lf 132503030833297) (lf 132503030833297)) (lf 122060556427466) (lf 3514795)) (node (node (lf 10256632915856606773254) (lf 98961818452020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325103) (lf 7231871351402665394188) (lf 12819325103) (lf 12819325103)) (lf 57731273252903) (lf 1106006)) (node (node (lf 4228112411) (lf 1008922871206674486) (lf 4228112411) (lf 4228112411)) (node (lf 50032947060803) (lf 7674728331454972461094) (lf 50032947060803) (lf 50032947060803)) (lf 811091) (lf 810733699665920028))) (node (node (node (lf 4630618117) (lf 128655746220096) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 981901275053113428) (lf 1417261) (lf 1417261)) (lf 132506252353681) (lf 3244351)) (node (node (lf 1302663) (lf 918828887084433452) (lf 1302663) (lf 1302663)) (node (lf 93091568025196665124454420) (lf 7305676339897124077576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1826911) (lf 3342703)) (node (node (lf 87970997764232) (lf 954862083894837300) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033730115) (lf 7305604288900155785236) (lf 5033730115) (lf 5033730115)) (lf 109412288167125515646877738) (lf 981883684142137396)) (node (node (lf 53328528793629) (lf 954865383637680186) (lf 53328528793629) (lf 53328528793629)) (node (lf 8043708269824413548682) (lf 7969930285327948841008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1827007) (lf 7822284264148849655836))) (node (node (node (lf 1122439) (lf 131955086458956) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1080992561483350122) (lf 792728653582860428) (lf 792728653582860428)) (lf 120960776315076) (lf 3244363)) (node (node (lf 5436088337) (lf 8855491092258906521644) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 891787500392595464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332690018337) (lf 3219847)) (node (node (lf 120409073868947) (lf 1008905280631341108) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 7969849206241004863510) (lf 56630687899719) (lf 56630687899719)) (lf 15906726061) (lf 981896878281670732)) (node (node (lf 12953329809) (lf 8634031095177303195712) (lf 12953329809) (lf 12953329809)) (node (lf 121509793849541) (lf 8560262135479863541828) (lf 121509793849541) (lf 121509793849541)) (lf 3211535) (lf 11543167020))) (node (node (node (lf 1155211) (lf 15704342630) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 7674476113383164837896) (lf 11879702699) (lf 11879702699)) (lf 66526426882121) (lf 3490133)) (node (node (lf 10403094675) (lf 8043618184630142189620) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 7305577262904345001996) (lf 4362575901) (lf 4362575901)) (lf 1013431976714764448) (lf 1008892087766876188)) (node (node (lf 88521223397525) (lf 1053947873035026486) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120453641) (lf 7305658338692754096160) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913457) (lf 10469572636)) (node (node (lf 99517413499013) (lf 1053954470104891464) (lf 99517413499013) (lf 99517413499013)) (lf 5436465223) (lf 3244321) (lf 116560312827956))))) (node (node (node (node (node (lf 548869) (lf 128654940913716) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 116556286296136) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 3211559)) (node (node (lf 24740957921293) (lf 810742494550982700) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 5682272789415183171592) (lf 12819226791) (lf 12819226791)) (lf 15101272277) (lf 3490135)) (node (node (lf 46732801187861) (lf 7527136372163099492404) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 8559955859918876213260) (lf 35738356244535) (lf 35738356244535)) (lf 15906709669) (lf 12080021515)) (node (node (lf 720662262378037388) (lf 119852807815222) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874309) (lf 7674728328156437577760) (lf 57729796874309) (lf 57729796874309)) (lf 13577312604388730732592) (lf 10469965852))) (node (node (node (lf 1204363) (lf 12482838586) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 981896877006602316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 62128917192777) (lf 3309873)) (node (node (lf 647199) (lf 1008900880973873196) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 7231844327605877866504) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101305051) (lf 3342697)) (node (node (lf 86871553228934) (lf 1080962874132201524) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592289) (lf 7674611223571009454092) (lf 4362592289) (lf 4362592289)) (lf 62129454243913) (lf 1138790)) (node (node (lf 10805829787) (lf 119853613269046) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 8191246172719034187814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958517) (lf 8855247889082935050268))) (node (node (node (lf 13221568645) (lf 704584) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1080980466855444564) (lf 26941055082509) (lf 26941055082509)) (lf 1080987069898653840) (lf 3227973)) (node (node (lf 1695919) (lf 8265060173910305767468) (lf 1695919) (lf 1695919)) (node (lf 4228309031) (lf 7674701293364533772296) (lf 4228309031) (lf 4228309031)) (lf 12913148743045081579550) (lf 3359091)) (node (node (lf 118757994430600) (lf 1053941275965440052) (lf 118757994430600) (lf 118757994430600)) (node (lf 1613893) (lf 7674755343157132083220) (lf 1613893) (lf 1613893)) (lf 15772237994) (lf 9328836662)) (node (node (lf 10625756967207516225552) (lf 1053944575440011322) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 7674737351848366751806) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 8855301932278463594524))) (node (node (node (lf 1188959098322862084) (lf 14228062292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 765696606900404250) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3440973)) (node (node (lf 14026940557) (lf 918833285130797108) (lf 14026940557) (lf 14026940557)) (node (lf 12752216234) (lf 8560262102494514708488) (lf 12752216234) (lf 12752216234)) (lf 1585320401457250336) (lf 3473789)) (node (node (lf 8043618172539877081226) (lf 1080962874669400116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113263053914246) (lf 7674755344256643710998) (lf 113263053914246) (lf 113263053914246)) (lf 1941677) (lf 1008922874092453972)) (node (node (lf 2617548835) (lf 105561170034752) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 8191291226307494019142) (lf 114912724033677) (lf 114912724033677)) (lf 3162391) (lf 116559775957036)))) (node (node (node (node (lf 286739) (lf 12885426230) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 1053962166686400584) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14027448523) (lf 3326247)) (node (node (lf 81000833945388945089052676) (lf 810742496698466348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 7305586267904576503816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12765696389844703002698) (lf 3473755)) (node (node (lf 12147990677) (lf 8265006135112823734324) (lf 12147990677) (lf 12147990677)) (node (lf 11732417495893667069982) (lf 7231799293808627335180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15839592612) (lf 12483354682)) (node (node (lf 990879889489035404) (lf 981896874993221686) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259970569) (lf 891800694532128800) (lf 57729259970569) (lf 57729259970569)) (lf 132506789224625) (lf 7084324429206577840156))) (node (node (node (lf 1597587) (lf 12885491776) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 8855491109851092566092) (lf 129205167055019) (lf 129205167055019)) (lf 101553901350691461298454544) (lf 3227961)) (node (node (lf 1187975) (lf 7084387488397454164012) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 6272640657369000624136) (lf 3959873587) (lf 3959873587)) (lf 15101305045) (lf 3457387)) (node (node (lf 10805764233) (lf 8043699249423435006004) (lf 10805764233) (lf 10805764233)) (node (lf 106115691323553) (lf 7453376395475658784780) (lf 106115691323553) (lf 106115691323553)) (lf 1621361843598311496) (lf 1106040)) (node (node (lf 10671579287) (lf 1080992560946430006) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 8560262121186212380714) (lf 129206509478091) (lf 129206509478091)) (lf 1007707) (lf 918820090991263772))) (node (node (node (lf 11074183301) (lf 16107044936) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 128650914381910) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12544308436063486623812) (lf 3260743)) (node (node (lf 2214731789) (lf 8634031084182186917932) (lf 2214731789) (lf 2214731789)) (node (lf 4362526773) (lf 7969876220142187741192) (lf 4362526773) (lf 4362526773)) (lf 15101321423) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 981883681659109428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 6272586621870053474326) (lf 14295802051) (lf 14295802051)) (lf 7315742765) (lf 131950724382774)) (node (node (lf 15100813471) (lf 105561169920064) (lf 15100813471) (lf 15100813471)) (node (lf 44535388872717) (lf 7674737355146901635140) (lf 44535388872717) (lf 44535388872717)) (lf 3178761) (lf 954848890963263516))) (node (node (node (lf 1188989885118226438) (lf 14630568026) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449485359) (lf 5534653800828964536328) (lf 7449485359) (lf 7449485359)) (lf 12617996333166656798742) (lf 3211601)) (node (node (lf 11879587985) (lf 98962892046388) (lf 11879587985) (lf 11879587985)) (node (lf 104466155389082) (lf 5903624713299868942348) (lf 104466155389082) (lf 104466155389082)) (lf 123710025179345) (lf 9328574471)) (node (node (lf 15944730714125) (lf 105557948629046) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 7453250302382673575962) (lf 113263053914246) (lf 113263053914246)) (lf 62129856929839) (lf 1053962168901124186)) (node (node (lf 11476967587) (lf 981890279936835648) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 8191291228506517274698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293463) (lf 131952938975276)))) (node (node (node (node (lf 1138821) (lf 704566) (lf 1138821) (lf 1138821)) (node (lf 11208507526) (lf 128649974825032) (lf 11208507526) (lf 11208507526)) (lf 14966972619) (lf 3326251)) (node (node (lf 7526974222789667537028) (lf 8855247897879028072492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607919) (lf 8191029983444245594120) (lf 132504104607919) (lf 132504104607919)) (lf 122610379350171) (lf 3408225)) (node (node (lf 117110136348821) (lf 864790092555223092) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575611) (lf 7305604284502109274124) (lf 12953575611) (lf 12953575611)) (lf 57731273482279) (lf 1105992)) (node (node (lf 4228128799) (lf 1080976068271767606) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 7305766428382346068006) (lf 57730333745161) (lf 57730333745161)) (lf 132506722107568) (lf 810733698457960476))) (node (node (node (lf 872488965) (lf 119859653066816) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 1053958868151484500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 132506252353741) (lf 3473723)) (node (node (lf 1302667) (lf 7527136367765052981292) (lf 1302667) (lf 1302667)) (node (lf 3557187605) (lf 7674593206973476683784) (lf 3557187605) (lf 3557187605)) (lf 14832803997) (lf 3260783)) (node (node (lf 14563942549) (lf 918833288083767348) (lf 14563942549) (lf 14563942549)) (node (lf 106115624206496) (lf 936825695689637900) (lf 106115624206496) (lf 106115624206496)) (lf 109412288176133265261609034) (lf 98965375074356)) (node (node (lf 14966579351) (lf 8043645209526441345082) (lf 14966579351) (lf 14966579351)) (node (lf 129206509461699) (lf 7969885249331675054128) (lf 129206509461699) (lf 129206509461699)) (lf 1711434936395595836) (lf 8633913981795782049820))) (node (node (node (lf 188423) (lf 123158993305676) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 123153356210272) (lf 97318390243469) (lf 97318390243469)) (lf 121510599237829) (lf 3457353)) (node (node (lf 3288473609) (lf 981879284820557868) (lf 3288473609) (lf 3288473609)) (node (lf 171528109342772) (lf 7969885227341442498568) (lf 171528109342772) (lf 171528109342772)) (lf 1008928926708908190) (lf 3473785)) (node (node (lf 120407060603027) (lf 1008905279423381556) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295801989) (lf 7969741119849947774998) (lf 14295801989) (lf 14295801989)) (lf 16175177963) (lf 9060401224)) (node (node (lf 15100813469) (lf 954868679890862144) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082885) (lf 891820485741428804) (lf 114912724082885) (lf 114912724082885)) (lf 3326217) (lf 1053928082765594652))) (node (node (node (lf 221195) (lf 128657893703776) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 7231754255613330292744) (lf 4228243495) (lf 4228243495)) (lf 66526426882133) (lf 3391829)) (node (node (lf 1543675923) (lf 837768491569725492) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 6493920523659648335884) (lf 4094124061) (lf 4094124061)) (lf 123709890896033) (lf 85771235541020)) (node (node (lf 10478020867438799962124) (lf 981890277923356726) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 40136939708425) (lf 8560262112390119358490) (lf 40136939708425) (lf 40136939708425)) (lf 13503516619794991923246) (lf 10469425180)) (node (node (lf 1315075282931302404) (lf 105561170165824) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707854109071898083468) (lf 972891876104011856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3490077) (lf 105565196386356)))) (node (node (node (node (lf 1138823) (lf 15704342582) (lf 1138823) (lf 1138823)) (node (lf 32438613270563) (lf 8634031101774372962380) (lf 32438613270563) (lf 32438613270563)) (lf 62128917192783) (lf 3522861)) (node (node (lf 253969) (lf 94562832269356) (lf 253969) (lf 253969)) (node (lf 132504104607889) (lf 6272586614173472079880) (lf 132504104607889) (lf 132504104607889)) (lf 122060556427418) (lf 3359079)) (node (node (lf 10256777031044682629126) (lf 981883680853655604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325087) (lf 7674593209172499939340) (lf 12819325087) (lf 12819325087)) (lf 61029808136231) (lf 14630838362)) (node (node (lf 6375596059) (lf 116555078336566) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 7969876236634862157862) (lf 58829979623499) (lf 58829979623499)) (lf 811059) (lf 7527082315773431414812))) (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8634085149367948017748) (lf 26941055131685) (lf 26941055131685)) (lf 1080987069898670284) (lf 3277119)) (node (node (lf 1433735) (lf 1053936877918814252) (lf 1433735) (lf 1433735)) (node (lf 1482916) (lf 765686710825992200) (lf 1482916) (lf 1482916)) (lf 53332690034775) (lf 3375473)) (node (node (lf 972865490509791368) (lf 8634031088580233429044) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033746499) (lf 7305631310497920057364) (lf 5033746499) (lf 5033746499)) (lf 15839617226) (lf 1008905281906409524)) (node (node (lf 53328528777233) (lf 102262635151418) (lf 53328528777233) (lf 53328528777233)) (node (lf 8634004080183119200394) (lf 8560262124484747264048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1818814) (lf 864776896133988380))) (node (node (node (lf 1237127) (lf 13691191372) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 666609718516678668) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 120960776315028) (lf 3260747)) (node (node (lf 5436219409) (lf 1053936878858616876) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 7674755336560062316552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332689952801) (lf 3375485)) (node (node (lf 6862900449933387776138) (lf 1080962874132447284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98530627489893313900199942) (lf 7305793441184017317910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1974509) (lf 1008918476045942860)) (node (node (lf 15101075617) (lf 8855392024062220468288) (lf 15101075617) (lf 15101075617)) (node (lf 112713566560397) (lf 7674755370644922777670) (lf 112713566560397) (lf 112713566560397)) (lf 3244303) (lf 102266124582956))) (node (node (node (lf 1269899) (lf 16107044966) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 630578722004631560) (lf 11879702695) (lf 11879702695)) (lf 53332287332425) (lf 3539285)) (node (node (lf 10403111059) (lf 837768493582991412) (lf 10403111059) (lf 10403111059)) (node (lf 4094074925) (lf 7453151215494289850380) (lf 4094074925) (lf 4094074925)) (lf 1013431976714698912) (lf 1053928084040663068)) (node (node (lf 121506840682651) (lf 1080969471201902646) (lf 121506840682651) (lf 121506840682651)) (node (lf 57730333745223) (lf 7674593220167616217120) (lf 57730333745223) (lf 57730333745223)) (lf 62129856716849) (lf 10469687324)) (node (node (lf 12148121765) (lf 112158239719496) (lf 12148121765) (lf 12148121765)) (lf 6376005711) (lf 3277089) (lf 12080300084))))))
set_option maxRecDepth 524288 in
private def p21096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c22ffc6b90bfd170e36e85c28c071b7430145b78dd616da370c6e90b6d1b3637085b68d8f1b9c2db45a18d9a16822e2c6c70b4100562e280148b87170c00a4cfd80b233f2652c0f900ae3292639c4b718e534062088d00842701841094cd38b5e334a632c08118c9319e0408c66984b018c6124c3b81e230ea1dec0830779027603e809c813301f404c43bf81060efa1e1c0830785085e0308216842b018410a421980c2086211dc081047508ce0408232846b020411a4237810208da11cc0810471049e02f8126812f01f404b409580fa025204dc07d0135058603f816082bf01fc0af416580fe05921b5c06306d50db6031836c86cf0d141b3421b80c2086a308c6110449344e2b285ba9a23156c2dd461d8d8a1872687c04101c230da66ac19d00b20b3466a4369804200bc1b4436f80c60dba320c6950c81183606b860c9a1b0b2c3064c8d84ee067416d8c8d0622182630486cf0c79198e32186629a1703dc08e4c3980fe06cc68345e1808a30e2055c5e101551f2e0b687ca80e3008c00d80709a1303cc20880c89a0f03cc2e4c413019102462e480909a0b15fc2154849873e2122681c6490b9d3406030836c99ff0cfc6754cad995a02aa67ec271191933ee325865b8dba196a2edc08104fa03221e0c083078101ae02a80ab0bb61b6c2e7806b000a323a67cc29d019132be0558caf023d0f1604183c4986b30d42174cf780c209fc0644429871210a2679c19d00ee33ca67ac2cd0c1933ce07c82cd0c6933be1fd8055067e33ba678c05519df0df41b045df8156177c2e8806a8bcb17940554ced80aa047a675c535075133a61a1850c9867137c6194ce78ba219c2672c5db0155338e1968290991f323c10546c98dc61b242d04ce18b1e0a9a66fc0550072019a65ac5d10c49325619482908c1b015465a86950c1a08240078005192932d602a85d50bde32d2656ccad041d18fe35c863e99bb163c1524c978156325c0e34cdb847a0a8264ec015015632742e14c9f8102327a323c6cf0c8d194e32186528b9317240554cd983de08122eec5dd015530ce055842f1866176a66bc0b10541335607c811c84470b6c1114cd3889a12fc24846c380c21b0a668c0790445331603e80e504ae33122e3c5c70ce5084e13f8212989b16dc36886e30dc117362e6867c8d8709fc361468b8dc61a2a369c6d50da5178e2f180aa8cef1b8c33b46118c2231341464ccf83b60cda0c1c0e303051b7e36f85b6999b1b6c3084ccb83d6147c1084cc98d9e18222e8c6cf0ba118d602b80ab195e0492311c6ed0c69184e3098623051d331e644828e983716842db8c1b0d8d1b9637285b6998b012c04a4cbd80f201640f58cbd044a181c661c6dd0c2532b66568608990b076c19c460580b232f22e4c5db0db617622e3c0ab0b9217922e0c6050c1a17042e385cf0ca23212660c5df01553216642806a8c9b1b3c3264cbf8c1a1a543284cbd83d6082a65dc33f08d20d9265cc0f9195532de0228c28996b019c001811c9967011461b46238dba188a658c083081e0322655ccab015517ae36785ea995f17ac656c6cf0bbd32ae2f08c470239189e2e38626990b001c1b0418380fa060c64245e78db6179a654c05700720354643c0670156321c2e745f38d7217ca653c3470a2532960cd811c99470cb41464ca18db618122f8c6dd0be1327e0f7823a8c931b6c3244c9d8dba17720e2c5fb0389326e06d81c3193302ac64bcc870bf5058e03f81628bdb17b435c860a992b04740338c938bce1b6c2e74c438106310a648c5c70c191aae37186aa991f183405585c70bc532360f5820899170a34644c0ab0c42321e36d85da990b012404a4c8380c20a1c361c1ed0429172e2e586c299030074018820498ff011c614416780fe059a049c4b9012517362e686d898fb14a42d54175829605d263dc0f103c531e61ae846a98eb16dc2738c750dc131de08782c098eb1b8c34b4c7383a604440c44c71822a0b02637c4ab0b751b2e36585a08cf31b5433c46398d221a7431c46898dda1a22636c0ef054131ae2d0868d0daa1b2a340c6750dda1a02314c6d50c5131a614f82970191024e0ec80930315319e142823298cb0a0c11a4c63896a15941a883ec98c316ac27184478da61b5434c443f887e02d42234c5f8b4a11d4224844e98bb0064017835898b70ba41768c59810207bc142823498af0c5c1744c31868a30c262ac083082a0d141e24c5398a62b841bd8ad698a7312c571837f15a931461478c4f8c0a313636d862098970e441bc8ada9893193c623c6b90bd931160db812686cf018c20a83669887105c1e24c41835a135a61fc4b107ed30f62b485ba987713cc2098444987301740758070986f01740384c358c9230ce36d866c9863020c20a83bc985f13b42dd4c2781060d0c6134c2d882230ae031834106d130a602e80ed00e1309e1eb840f0779309620883669847080c0fd8032984315a460fc4b90b7530762db868918371bb436f4c198b5e15341cf853a982f16dc30e86c50dcd30562b48c13896216ea608c5af073e124a607c5b1055e0c1c17882dc843707c4141821a981b16bc25f844d091d302e2a883d0981330141698c07903611ec40b4c05906a11ec41c4c0385a62082600c9e713ea11e44e74bff8516154c12445ab8b4616aa5fec423084e28aa5fdc35d0731) (ReplayFast.packedGroup 6 0x382e2538de89bf715846fd4dff80fa020414d8dfe8e7f01f403f873e9c1316dc2fc81788ebb1be40a5875c9c0f08845334dfb810601f421b83f29bd3020c03f84cb09411dbe3b786fe8e7f12cc0ed818a8e77020c040854f1bf51ce617a85b10b461cfc39c873b0e7a15546f44e05873e14da701c44b08a13806228844b0e911a06041807f0952128a33fc68108a118ae315867e94cf16c4040807f05c6299c6854dff8ac6098231bc6af0c6d37f605b8027024d346e2d882f51a3537ee6a787608edf052c3b74df98a9e1ca26fbc12906691c2638682d10e1137d668582de9be7020c040854f1be3353c3a64def83aa0cd26f6c74509021d2a2e6c5cd08a137ae05d80ad088937a6240844b1b1336243724de79b36113a6f2cc930239378e02680989a37153c1108d1a9bc3303423d84bf0d161a5c2724ddf83da08521d4c403067e0d9467d83a89bbb101c19f851f06c9376e07c8cae9bb306c4172815e9baf03bc0d580c89bab03bc6e9c1ad019137462c784110885373e13e82511b9b07bc1194dcb87960f2457d4bb7976e0d7a59bc0f101c62c0259ac3fd06fa2edc1b14b33966a2cdc2038b32874b12341d24b3587f62cd26e4c69b0dc1371e29a85729b8b020414280c881ef03dc07c8aec995f015c65746098c120c3a6e1c26903d208fc1124dc1881614641b04dbf818e02d46dec071042936ee2bf82909b7306bc07f81269b6f06c41728285064136d61728c669b670964154c0e501310a8e15480b3054536c619c8d210a0536be2598da296af0b245ab4dad889211cc2284dab895e16ea6d4c0fd02bd369e1a3844e9b4b12b46c04da38ace16ea6d0c6c70b96161a6cfc0e7013136761a183589b3719f43704d998952117a6cbc1ff058914ee36f86a90a75365636386af0a79364e1a885129b23076c19a4d8f895a362a2fbc5f70dc1363634b84e29b17056424f4d898cf211426c3c1ff057d36162558d1287a710942a883d29b07129c2dd4d118962344267cc4b11b010a5614a8cf89b03157c2dd4d7f85360ce2115c22b0a8135f636f82ad0c460b8a626cc4d0b5535ee14d85949af30ab41714d7783de08d26bac07b00ea10941e94d738b7a0ba26b8c44b092535be02c86510c9a3244660800b041535b603d84070d3935ae00c8204812712e404980c900fa062a6b4c04d012d359e16d83109acb0f041e28343187d31260d680f10b911ba602b84690dd231240924d638076035c1c780689ac312cc0c74d0386c22ede681806897672ecc5db838d17612ece1bb83811765357e02080969abb06bc07f815e9ab715a41fa4d59859204726abc0eb1aab011c61b4d5383420b3408e4d5181fa069c0be815e9a9f15642a24d4d893a058a6a5c23f03d2184a6a4c2a5018e110a6a3cd4707fe10245ef4d4797de0ff45f04d45896e16ea6a1c2cd19aa17b410444c58d2613126a0c0cb186d34fe25c8d1299c303cc6704d3d88320dba59ac401166934ee22d85ba9a73017c0da80c89a6f175c339842e9a6b156c2a24d3385960472698c2cb19f934be00b8c369a5b16342dd4d2b819a00dc0334d29818e1102693c4b50b75349630181f69a470c540644d21850206e46834d1f8ac2307a68ec0fb024d346e68582dc9a3310641b64ce599ca33f268bc2cb1949005662380149a2b16242dd4d0b8c461b7a684c34106b133fe1c9806e99e701a4003835e98a309ac28d857d18a2082a678c4690249071634e81c499db17440344ceb896616ea672c60b0c620b5a309c2690c260892343c6870b41332e2f38ca4997f0b6419183208c2301e411f81e90c21096e12d85ba997b019c6498ca499771b8434d84e2995b03c42204ca98cd61b8264ac44b0692113a647ccbf06c118461348610812301d40484c8d80b2323a629c0591959170602d85c0989706546544c4580b23232111c079044510a606c8428981709b464a4c0180f633aa5ffc07b19fd131e20684c68ddb09dc67946eb80b6332a374c40519751b9e2918c528dc7301460046dd832a342a36dc0631a111b560ca8cec8d9f0ff467846cd84e232f2365c39318951b1602f8c4480cf0154033406d80aa01b2034c05500d101be02a806e8a7716b429d453d8b5a14f229cc5ad0a7114de2d68536891f16bc247420980b20822112c0790449053603b814c829f01dc0a7436180b60d821d3c07b074d0d7e02d835e86cb016c1b2436380b60d8a106c0590419084602c821084170164105420f80b2083a092c0570249047e02b811e8243015c090412380ae048a08ec05702390e9603d83a4811f01d404746bd884a302a15ec5a7057911562d2845488a7169422944518b4a1142113c079044d0ea603d83a885bb16c416e44938b5e124a248c5af09210b8e2d882e285c316c417042df8b620b7a227c5a5089d1aee17d8bfe8d731b5436546838daa1a0a359c6e30d99199637186648c371b8c30d46a38d9e1a8a317c6cf0c5d1a7636d8ce48cb31b6c35946458db6196231dc6450c7518ae322862a8c3f191430f45f98c8a17e234dc69d0d351a4634e86908d0f1a74343467d8d3a19f2335c69d0cd517de34e85f68d5f1b1435746698d8a19a232bc6c50cad171637685c48d531bb4354469f8dda1a7a321c6430d791a9e32186a68ce7190c33946958d2a1aea352c6950d4918ce34a86328d271ae434946318d72)) (q (ReplayFast.packedGroup 6 0x9cc1114c0b81b6302a5ffc40317fd131e0d284c68dd709d43754dfb8952362a5b4c1b316d10b862a582e09bf3156429f4df58a3e1cea6f9c419185537c621284e28d8f169c2d882f30d8d37b618b85be8ccf16ac36986669bd3076c30f424b982e092a6edc1bb05120ce26e4c27f043136760f682169b3715642874d5f9a3a051a693c0e701351cee3af873a8df3079c104467f83d61be2236c44908da11dc33f446d88ee11242364d1b895e117a689c37d16951dc6428852510951b9e3b886e6961f0bb41288c5a8d971dc457186cb15cd1dc658787709a17079c13b82089a0703846af409181a610040484cf384ee0b1c6294c9d81aa019a63cc55b076214fa301c6030c0d1c3628f870c98cb12d42304bad8896113a5c3cdc909d12dbe277848b09ad2da624d816096b313d42dd4205840a144a5a9c1a3169f11a408f4b4b96960e241c78be896972f3c1ca8bd487e712ac1f94b4184f209c45d64aa7954e2aac1b88aa88edb0dc454945c786f61db2216c5c708592cee06b826b0d3a32bc2e7800300cd2c5e58b8bd1072e2f5258bc38d071e2faa589c37707060e045ee4b0f87020df41c18bf4961b07ac646460584e21812585c01106c92b7e2b185ba950706540e34a8195be0f3453e4a67970a0df45c347718ee20e4c1ca8bea8ee32f941cb8be88edf193c3268c471982002408f476d86ea2b323b5c65b0c0d1d9e13b8cf482df06545b4416b82d62dac0b78b1a82d705cc0b58b168ecb0ecc29f47618336376a3afc013000a340a3aec55f0a191d661be838916811d56541837115011d3e2b08d268e9b1124227474b842217b40924749862e0cda3a3c4ad0b751a1614d82048caf195c34246878d0e31e23a1c5d30c9e0df4679473d800e01a239dc5c104150d7e19d837306bd1ce60f3870d84f2082a32ecced0ce1191e323865c84a70a0c0f8825318ca155c152470986860ef2380c48d029d03e60cd80f902491bfe02b81a30bc51bf624d8c308df309c4108443986ae013c28941e183c210e427f46f583163584357c0fd02cd1a3e357868e8ddf018410a802901911b762aa83d08c3f12cc27f45dd835637122e1c6c10b0d0e8e18183a28b43062c0c4804901311516287850d00a636721d1c555011a0e86363866907a90e7665486bc85c315ac28285368567121c6cc42b1809a027210fc733002a1c240bbc07d0102159c0ff8262802b0054388410583be0cd2081c4b51a25024e2828c1a802b0054399408b81162c4c1e48b0e81170f2c1e68b62810f109465d40739b92139200fcd9b1b5900566fe87010126007c2a286f70e960b8400a8e0b0e9100563a28df30dde0bd42d185b100fa01cc040807f0296112c2db86df0bf21a243548d710922021c3a1808d073a2c54585817902ee087c0828103002a1b72043c405029637cc37782f500fa01cc040807f07421d3c5ad874d04420e8c58a8b4f14ce021c04581a30b3e0acc15885390b8615bc2ee43a1896237ea170c6810e92052c6f986ef05ea168c2d8808300fa01cc040807f0b6e187c31d85a10e6e1bd45ad874d04422c541718b6f169e0b84124808701160acc15883a1074609b40d08c9c8deb07d415f45a19be60bd40418081055a299c1108df08a8b37f43808093003e151434086f50b421be46d5876c8df7077c0a046f9855e0bd42d185b1017200a403f814b0df216dc31d82df058e0b2410a8b4c8df3020c03e85550e7612d41a883f48b431c040498dfd003e151437a86810b460b442d0876d0df21cf22d0c549055e0bd42d8807d00fe052c2db8a670c76168416f8243060a0b1c1648333169a1b0c5a546f59bfa1bf416886f50df3121c0ef811502811bce0ef83388a8b1c040498dfd003e15143798e0d0df21d9c110854f055e0bd4533814b1bd21d9237cc2210a9e0abc17a85a300fa020468d8a670df20b24586816d03be2d4a37cc5a300fa02043b58477167516861578b0b05920b7a2a2c2af1bfa1c04049801f0b46020c040870d094e12c42a282210dfe1bec37c839f0b422d6237fc2af0b4608842a782f50b62346c2db8a67060a187c3ac875c8a8b1c040498dfd003e1c3425884a70b720abc17a85a30b6201f403f854516b61d843b7808d16160b242aa8df48a8b020c04085450dfd1c3604180810dfa1c34255876d02961ce46a787708e730abc17a854f1c0d1c3637e82af0b4637f403e80810ebe02345ad877104422c342d0c2c91a35007e39f874b0eaa007a0c3c5a10cfa113a049c70100fa01fc38680930e8e1c3437940939a161bcc26c801f817602e405b801f00fa01fc0ea818b030e024c2568101021e0b4439c4d0b89b20bd42d185b100fa01fc6f986f70eaa37b43a286e10cfa07540c58187095a0404700475580fa01fc3a3c4b703aa062a386c70105ea168c2d8870d0eaa37cc3a286df0d021a243a4814b19a61d1a3aac70d0e0237f43aa476989ae16fa3acc333011a0a2412547558b4601f40408b5b0eb21da459d84850ea91d663408729055e0bd42d1807d0102153c1108b3b14ce12140a5875896b7020c0408d4e8e1b1c046fe870c96770bd42d8854f1a162cea386c48105ea168c2d88df90b6e18ec38680830102353c2d1807d0e522cee15782f50442346c17182c9161a2d6c0b6816f16a604dc59d4e0d810602046a787289bf3020c0408d4f1bf1) (q (ReplayFast.packedGroup 6 0xd0c017840f018a05846c5856314020bb26c5c0311a2935ee17c82ff117516762ce89f49ae312dc6c04d1585da0ba41428234989b168c6264ca78e9e00921bfc39107160dfc5e74c6b804a306e2548d80961f11c422f4a478952014c0278460840b157c10249df9c3a08d23e2c55f13bd05c62b18d7a804b37b40b880250abe1f1452385bb07820f0c25980c5122200bc1a18161161e144a49fc4b3127d290e2248a48927f058417647c58abe1f12012cded02e2157c49f80250f8924fe2af817107820f0c49f80c5122200bc00e83430a26049c2f0848904a2290c0a14a478ac20092521c0c5024e04640a285bb02fe0bb24b9c9730b5528860ea818e931f0b444c749ed881e27b24fbc44b1365009660f8024914f0b4445348a585a2229215bc2b7183527b621b83c093bf0f041e1840f1af608123e2c2050f8a0f120b8c55f02e1277600d821282e331bc0b849db85a222724e8c2d11339246e242891a803f16944be89750a9e007a4d9c5a51bcd0f86634833882e305c41f0893f840a24fa4abc2d3120d24fe3e283be91470b44451493d83be13f23eac2d111410816018801d04091f1606380b5054224423dec54f0a9a222a102c34304091e961ac8512812f012c04b46b193be27820b8c1710b761264176459d859e26b2229c2d510f505c610e81710e8e0e6c6c183e108a616744ee893e8b3b1ef449e85a70b3a0b544ab459d93b60a744e8445388a6167470c89648b3b114c6fe863888a7169410e839b0d621e94229859d0f99114e229854d13aa1eee16789988f4b35c43d289368d6308741cd89b30d620b543dd87d50f8926ce10e839b1366114c2a682d513cb0b444b849b3843a0e6c4b087a505fa1fda4b0c90705a6239a4abca21053a290a49ece1512560a7449e47d58b4a0a7417c877a8b3b1f243ea82f90539114e2d28301020e36542ce84529223103c2ca47a58a9a169414e85ad0b4a1b8433e8d950b3a25844ab84811b4e24421f0c5bb0932315a1d5c40f077d02160428264853b153468a41e3868a10541df41718956362c012c17105ce0c7c0b88c6f136616ec25883d907c20984131820103f20a7401280830f4a078c1d580330bc20bb470380ff0279277e16789a093670a6c12f826107c2096a4b9c6d10d1630323cec2f70f3924462d185ad0dca1b4c28685230b5523c6168877689cb0b4440f444789ca111c2d5463991e2244a171c63905c5114e2d685a50dca3654314867908a51bd60ed86f4921f1a2c6c647bf85aa0b444b94025804a1efa0b8cc1f02e123a616989108f8f250c3e1c90905a623a23e0ce27121d07260e480c88f7f03041e247a5852a16520b8c1710f4a08ec14285be8f4b07bc289825587ba16ea0b8cc6f04aa05c22cfc5250b5514ee29585aa838306bc07f816082e30e6c6f68c130f4a16b40b885a703820c0417c87c30f7a1f0422587bf0f561f1460682ab0a0a31aa0e0c1710b4e1e946f6821d073607042cf87c70a9614ec2b582d513b51f1e6f682d513bd167e523854b0a7615ac52141c182e2169c3d28ded043a0e6c0e0859f0f8e152c29d856b05aa1f123e3cded05aa1f1a2cfc1710b4e1e942d6821d0736041c2cf81710382304c16a81071bda0e6c4f989ed0902112c22886750d1230344f2494785a225fa0e0c1710b4e1e9410e839b03821f642a5853b0ad61f520e0c39b043a37b43d281710b4e07042d681070f4e167e2a586e51b2a18a433c859d08a7167c15e845303ea329a3d3c2cf13651e6e0788444838327ec2a5853b0ad627da0b8c7a51bda08741cd8e15128e05c44a087bd0a9614ec2b5893c82e3304c6f6839b038238440b886b19c1e1e6a0b8c2fd121e2434240817105c224420b8c44b0d5a1ac433c869102e1070610e839b03821e9c2a5853b0ad61e8a0e0c39b043a37b46098e231c4e07046f0854b0a7615ac16988ee9bc3254c6f089489c4f0b4c4764e2585a623ca711c9150a9614ec2b58910928f259c6b8854b1b2a14144b047a59bda304c3d28dfd18261e946f68e188f4b37b41cd895912261e940e089469ae31ea417e891682e335c40b884509c3f109c5c346ab8d561b042c14d158a0a365212ac255086616ec1ee8a019c3e1652373c47b090a2802365c6e70d95095663783c50686387c63783c50686143428982551a2a0f642ca4d159a2a0fda710c2cf1345251e4a8895912ca37844a34e1f84a2144a22ac48108a9357e6af81449af30bcc6bc4751859e1d42290c35d0a4114f635c86ad0a7938760f785129c3711fc2398a0a9bfb0b546fe4e1993f2385e16789b09c231e9c17e891486ab0d54100851293bb38444ee4e158b4616944a147c386020be43e14e1394b20b544f84d958b5a3652708c2d514891ef6708830105f21ef2708c7a105fa242251bc479146d383e16987969c1b0a6c1994e0b83e20a0c11d4e0781fa0462506c47f090211cc50648f185a623c2700c1a703c51ed617983010f6935f617985b11af937f6168897c920316c42d689008a7716b429d4dbb88fe120449446f589661bd23a1c0d90e85359e06f8dba966b036459a4ca381b6328a374c1a30dd1350e1398d669a2709dc6a1460d84d6183258bc41d1a2505d617b81748b8f0e0c2e34b1396262c5a380c19f0e0137460798dd09baf0a046eb4cdd81e633726acc1a11ab135d62a88d748447) (ReplayFast.packedGroup 6 0x35ec2ce85a70d621e9c3dd84250f7e16b43ea84731c411f56359869702b212b427184bd093d1efe00f8e168f4f1e9c4fd459d8b3a007e33e8159095a34fc0118d81145e1efc16a801f05fe276a00fc4811192169c4a389e5084a0b446fe85ad170e06ec0c4889d0202007a3e3c34918bd1ef671289148ea307bc70c46e78abe145233ecd3f0cfa07cc01186dd10061b9c49b8929128625544b2844b112d1b9e33e8d3f0046200c36e86e70ea223ac16988d112191d460f987bd0ea2239416988d112091d462258349112a27dc1cf88d10ea11ef647388d112ad1b9e33e802311a21f1a33ecd3f00461ef4373867d0b6a0bfc3ea88d711be233446088a588960e7c451c47f112b0d2421088948fab0bfc452848105fe16d43ea82d10896227c4548897869210841cf8895889e0f44334867a8cfb008c3de86e70b4e22546f08a550dc219f444b8a11144e0d2462f8a48912f37842d386e10d22008c44b8151089627dc1a4898d143630440a48c57059e273a44bc44b1bc2169c51889990556024c51648958b4e120444a88c511b21b441688481130e31f44d34895912a233c22585af0902169c4fb86e105a20d24348898b1822052462b82d512dd22564c788cf0b5e12042d386b305a21b444c08c7d13251b9e45388c70dce235446388968f7b008c45180230f7a22544d082cf13c2234618b8dee912b2254491891d0b4e1acc36882d1130631f44cf48cf85a2230e46185550a9a22a2461c9950a9e2282453c2ff114e236a44bc8970b4e1b8433e82d11322262464a89a491470bfc45188d0912b22542aa854d119d225650f854f11851ef64e88a4083e71ef40f988949267112c2484931831206340718098925b112c6084927803600c41ac48d98cee1acc2d7859b0b5a249c22748d58b5e16b452848c591aa15342a788c4918f23642a6854f118d2366514855511b1219643285291089249e5128349141d24966bd891705f622623fbc7f305a61fda491c5af0b5a28ea373ca550b4e26b446d8a570dce296415582ff0125247624282d11305246e4d6847f1319232e1688814912f0b4424082f891230b4440d46e794a6112c52046dd8dba24a44ae847f12851b7636e8dbb12351b76490848312750be64ce848313110bae41182cf1081055616a82d1101d05460aa8a0d0dce05420aac2f905d60552333c1891b72050217cca35148211f450142eb88ee120c5044155942a11d45264151947211e45034023822e25f41a884b702aa3604011834711920bac48e88b9096e0444491815102921b74465891905f225944aa8e1d12950be625b811102a2232c46482f911210bae4a68945126225644ae895b12420bac1cf847d0846199c1e84155896e055217cc2f90a56225a48cc425084e2462491c4b7022231cc6f1818c8dbb24bc496844d0db9247648e848508f2252a48ec92908f6247236ec933126e248c36e87bd0b463072465c949126a254c4b18927073e1084465490f99a612fc48746e38b561b6434d84e3084a258c2d686e31899224645c85ab189a1b443a8868b12262244606839f1247222c17d89069123224417d890c9227223c17d890a917316bc2d68950822f045c160489792322474713891e8ea3225417d89128dc7225c17d89148dbb24cc4978cd3182224b2229c52b12450be64b1852b12490bae490852b12b507ce2aa8932804712dc4be802302ab37ec0ac84d31c1e128a039c07f01020baa011c023096e36044be835111920d1c2d3811102a227ac371807302aa35ec4f789f913f607cc4ea415582a236044ba4151862e07540c7833701ca378a039c8c90b4e31ac4f589f113d2274c4f988b9139a1b841cf84230cd61b72011c4b702222c3c25b897d06a2044401181510376055425e8d8105f223242d382d514aa01ca0a8c18f0312378c0a8822d816a135a0aac4b71b020c8c4be835111920d1c70985ad02aa0b4c4bf41559456294a011c4b7022238446c0897d069e0d441e1843f06ae114c1168e2302aa008c019422d86461d420f9c39f0739008e0f9897d06a212dc6c0843f022238441a783c300460ba4173836b02a236e41168de703a6106c0644de7831e378c070813c83e725f41a884b71b02114c0888357069e379c0f982e51c45379e7088323078610fc71481d31bc606340aa80330ea3379c3a84e299c22063c0c48de302aa02bc01941f3863a25f425b85bb0a1608640f94e1180fe01f40c6497f85aa26b24bec4b71c2125d6168897492ef0c5c19a497592ee25c44ba897f12fa389e2128e1c9bcf0b4416a8dfd12de25dc4b8897512fe109c1cf8de69c47044425b818d1a2a31cc00d809894ab16bc2d68a5493d716bc2d689ea9c3b0e7c46549a98b5e16b44d44e1984fa08d2708c11108c131ae17c8c6a9c1f0d44703c343077d28ae2d38a5b1456236c50a839f05fe108c65486dc9bcf12fc5f748cb897e243c60648c9919215342a7854b119532e602b8cb891bb23742a7854b11c137866f0854d0a9e23326f0c8df0aaa28c2455c54f0a9622aa510c1111441235646a85551449369e2ce8a2f85a20b544bc49f78b5e27da46eca5d0aa6237a464c8c9145e155446e4d95826e0cd26c6c343078523262a8855311911a3623586830d19362e0be8160994f11ec2428a0a98d70bfc45c4a0184fe164a012cc6b194e00946b883c30782)))) (q (q (ReplayFast.packedGroup 6 0x3642bf8d3700dd379e6f38acf06fa2f626f3c37106ee2b824e0c5ad1381378e06a81c282a712b40a949c18b5e16c44e04b4794522d1c1e68b0094530f3c1e48afe8cbb036432e8a289bc30cec6e04dc7864e20ea270c3fd09c20de42174dbb881a1a72337c3c9145214d4337865b074d0146028811894530f24514426384361b0c1314c4b881a312a6d3c2751b8d056e0ad82e89b270bb40d882e6995b13dc65641cf839e13f2607c37d06e22b42399c38717c90fce39387330a521c6203ec07f010612ac250807d187615941f946bf884a13a22fbc44908ee11420bac5f702e9123e1cf854d0d7e123a30cc4af1b0114e612482210a7218625a5c623181d2cf62918383169505ae0b58b3c9a5f02e405b801506412aee0568d2e955f2abc29a8aba9b1f01cc6914d7d810201fc1764d7b8aca143a6b9c5650a1935ae2d6854d0d650eb61d684c90939359e18186b29ac316e42c84d479a1e04f26a1c4df0332071a691cdff0029346e24d8c409a0b32d41484cf182e2007a66bc1db09f9334e2e7806687cf0f9c6b44cab81b2267a546c0df151932a60d38c56892b12542dd4c95862e0cca124c2f50491323e2b3850e8a43149c2904c8980aa015c02d8a8e98e7066c0c98a8896ef2ddc66f4c61897e3182323c4a7096605821a5c5b904c1038619e83a70c8e0d2a020c04101c131ae0258d9e983b0b1c13b820e9823102c6fa44fb88220db2078c4fb01e213f259ecb3d15f92fc60768c25167f007461b4b3d967e05b459e49a195f62bcc57e840b03ce0cec1b989a0976f120c3fc4b97807201a24adc55912b6341a5c3c4170e110906120826905192dde65a828c96c717ac6ac4b5f816203142214b3b881e381a58ac2af05bd2c4e03c807716292a361378c891395184657b8af10c222bd252bc0eb0671294603c8269047e322a4e9c2cb13a529362b3850c94870a0c10a4a3b9ade0d8451ac00d00263232271c40d0802138a517c5590a8128b620685769457158c12f4971894e132c24f4907920e25c416a88e6920f0b4c168890694530fec21548b78066042416047c18f8222da513c4170779289663383329223244429f4a23900a287e168881c8d571aac29b4a0d80a6250a503c40507fe10345f8485b8aa2216a501c1a702bd27ee06f8d048bbf01542ef45c981da01740dc85c893f3020414180c893ef068c67849f381da13bc46849f18e5e1c1638282d10e1527ae254849e93d319dc32a439d8aa20e720acc1591ae6363a4f3c40b03ce26824f2c14b19a5276e0dd897693ab15642dd49d385922e5a4e8c37717b5273e25485ba8b8b16c415685c48b9b17342d549cd8ac60a6c2c949cb84de359a4e4c19d1a851836165860c924712f449149a78aae15021aac56906a926962b28d9292eb159c4ba445d89521172049c5ad01251dbe02b8caa87e3015c3b743ef87e216e41f749a18a3e323c386499f871200ec03447438c16174c033800504151b563a1837d188e1b540088003176d1d8603b87609307129c4c1499d8abe16524c9c4871a3526462d882f70d651fde29287f6931f0c6c18c80c8927b121c49e4983899613fa4c0c95b0549244e5898acf12262b9a070c0e1013125fe0ed8d6083a70be40e9497583f2143a4a6c0af0182110249dc93b175a25324b7c95b0b2909261108248912f225c23b8483139525963fc84851005258e2af8cea869f0d3c23049318abe24c2451c42111460f442cd8ca89287020c4a1495d84fa08da4a4c0c71291256e13e854092b315146fc495784fa08ca16ec22105b91a7e058869e92a3014c286494b8186335a4a4c0b50541251e0f78238928b00b46b547c394921f0c5274943868600ca49ac34312220ef2499c3c30686144a498c01b00621e92494c11f00121a72132c29b04c9248e2028d46923b0a1411d48d98a6a089217cc2f9090a236248dc5a71c29245e1438214922b11a43b0491386ea2b5a3dec7bd148628f20a9c153093d243648883c091b3260c4c484811319235e428887b0842217a29cc6a90a712316462883491ab06dc0a248d188261102467cbaf17960b6c5bb48c780b22cea462c2d50ffd229e21084e8914b369c40148a18a9a2292427c5a71af9074e48d89a08393074c0e447718ee2213a23fc42108fd1fde2a88c4c85d70554175422b8aba08aa23fc34908fe2f62175c2eb101505560aa87f686270c4c6914897939211f44eb489596c62a341be8b5e8fab0d041b547c3873e288a3e0c2d3114114862b585208923124436f47bf83b625da3dec44b089a28e2347c68f1821191641982d31029176632285d88f7705240c447a7884a2e1a371c41709ad1afe34785368d630e7c1e8469f818a110200fcc77003d19f60f782be8c73031c3b4459d882e0f020c6c679031a1142288cc1d126512463448490831b040416040238d3e1afa00fc0231a7e19f40ac8da51192007c70a818d126e250c4ae889912ca259c21285ad18ae36ec48b82fb0fa90636011867d02b234fc6d2801f1c2a2324256859d18ae1f0c2408d8f097a18e42d687bd12c2109437187d509c6148c4898697089219dc228844f02020d1c498818d009614422cec67d02b2315c3e0801f8cfa056462b85a7004634fc33e8da5003e37846bd859d0d621e9c3dd89f913aa279c2d6842508e61f523ddcd3f0cfa008c6d2801f1bc2) (ReplayFast.packedGroup 6 0x2bac07b8b4f16091d2e134823f19450bbe033806d01b20e3c1c18b0115f630b457e427b8352069c69c8aea848b0db457e407180e236f4536407184f601c40d48aef01aa01540db8b05036a2be40c880670ba2086c57a8273017b103458440719b7a2bac03880bc8447019c0e4c03902f7377c57840bd8186085457781ab15f2069c07b8aed018a030c05e80b714be29840f281ed03e22bc457a82ef05b607240e68779104a0bf40bd85f90b6e09141118b630c2901c65848a6d0dfe01c413dc03919a62bc2038c07101aa064413d80670012379213dc055032203540388cbd190e2bb413d81b115f1047608e874a9b7b02c40618dbc9c271a4c32746ff8816101c37f8afc9baf11a41b146338b9e179c6ac40718162030c10a821b03da2bd4578807904ea375c319807114d9375e1648af89a8701dc3b74cd38186377a646c50915f5312e12882a4823706ec08d813c8e87015413c851b191a1a740028cd28d6b14d47098afe8c8309e41fc85748c6706ac0dc8aef18962c12304c1b5024d0c2e0988aee857303646a1420d95f60cec35a41239c76079c0098aef01ba0654106860b02461d0c0e1c279161104763048b0100b6004c577819507fa03741648327024604742f785eb0c8218cc2fe827305ae070c15c830b00ee375a185c1790bea188c6bc830a823b004c577819500b604740048dd7815609ec584412380262bbc06e8195188e17fc091811d038611a407a80f702d22c145b48ce315fd082616481e704ee0824692c60b1992311c660880f80120472304c2c900262bbc1938195101e2bcc0f382770c120822407c0ed0592004c5778327060a004c4ee8331101d2cfe1648aea8e9732cc57840358b5214ba009c03501d2004c097caf3167e3922009c01315f203a409d8d55186e2c0c57d812f003a2bac1668811070a309458041218df22bc201ac12115f9004e00980348dff0d9c57f4207871e037e1b7834115f500d602e80e90bba2bd41388cb315e2079c61b812f002e00d45758dd705962bdc104823f1a4a181a009c0131b7e2bca009c41515fe1044580841907f22c2406f8af71aae004a06fc27901d232cc57f807b160a2c0406f8af103ce081c097874b15d6082464886fe98ab146c584474b95e60b2c62a42119c2a110a007c1a100ae0b340058cc10c6a3324007821080170024005874a989f15fc06f8267050e0a145798af50d462bc43028c4f1c49392e133827f05022bcc57c81eb059a03e610885ed01f1097612e823f0fc5372e2bc857f088a2c0265fc27516112dde134823f16ee32fc6684c3388d238a21ffc3ff1865047e299823a802704ec57d83ef1b962c0c1c2884280230044009811f0bda082a494c64f0ca2311c648811f001e082a338c6710cda17ac4944e499b7e0dba723c05d01d60322722c37d07022c042778b0284db065c136869c84e701e41398cc09c872cdc2008b089c73172457e4ce380b60fec03d80dd1c720dc41bc8afb1606355c57b89fb1c7e1a742fd86211c6e109c6714e3f832a04cc5754e399c7e38e457b4e418afe2c2271fc41d0736355c1f78dcb108538d671a8b049c73388471c4e3d95e638ee28f8b089c73016c03d83fb065a2a345844e37865a071a71ac46908ca2bac719c133160538c62328aeb1c5f04c4581428f95ee037c137857f04360a3c11f8af49c53049c5754b0b80e228a605a803106dd27ee1378b088b93102c584435f801e0822090cb091c5204bc5758e2f15ee2c2c579813b1606102c0748d5515f60dcc1af864f0c9a311c338812105922be41438dbc82430174090812301ee06440d081a300fe2be458282870b9203245808417145227ea585c26f0816147c165820f0c16183c623865316160482717ce290816355c57d813b16060d7c3278651188e32447178af304f2147c1658211001e0482717c0e913b938a662a84671c5138b606c80689c570df41bc8a6d1c5304ec5814e25847e0a3a30bc5351b86185c3218da68d6b146457d83750d6a37024eec9dd186d34e66528aec98a70cf46aa8afa8e872c3457a80810e8629b4191832d15ee0a040758e2515da01dc6298c8d0596079c5758af11a7209444a44e25961a36dc57a4b0d80f22c323a1c0591c4a1d0c03c80770646389e57a8db715d938860ca819315d636e457647438e8617fc68681c315d605a471082c715f2389403c807715ea2bb407f8dd89c4b1a7464685cf000a3272710c20f18a632840008cd28d4715fc13c851f08163884351851f0816193466483611c47004c3864e219c3a29b413c851f06f232cc58180e902662bbc575832d0596272c627820e9c3b037c13c8e1786fa304259dc3d71675314606d819918a138561eb8afa98ab04bc57545719c2a2bd4302860f0c8615c4299853515fe126c62a4e15883206e402e8dc501d22bbc0ca8db915d531462be851b04d6385403c807700162bd45768c5104160b94142823d0c1e08dc32185330ae138561358059191a178c66381e503d61a5411e8af50ae236d463385331a29384e1a28c2480d701ec1fd806a8c1b18345754cf599ea2baa707c21b15e91ad670786508a5b15fc137851907fa14b4351c6b50ae914b62bf851906f61a8c2964e118c4219642ba4e0f8d4a14b2703c291065a2bba6fec3f30af615f45808af705021b6a6fdc51f0676102c1b24df58802)) (q (ReplayFast.packedGroup 6 0x123426384651606053435b865f145a2ffc299864115e905360548b0108262c142078aff091a028c2f98693029a130c0df830a898f377470984c68c2b2c2407f8aed00ee0d8c0ce83ff15e6016437f85e30d2a00bc3768b050c2a147c1b58afc8c2b0d8c51685330c291bb61ff8af301fe2bb403b819d0dfe00bc69e86e795fa147c679461581fe2bb418283ff15e600b43208af5058e185236ac40108162c046128afc8c830ba411d46158cfe182c31f89c8823f0b6408f436386c6099c1ffc02d04290d8e0e18af2864f00c41b542ef8a3609e4105860f0c86190207cc27908d2147c07c42b98802102c2038b0115fa2bfc04186da84f7016405482c719fa3324139819703422bbc575813119fe2c0a112c27d05dd003657981e715fa1c343078cc91922194c0068e3515e62bf40f3870d0c16311c664840b04f201640098aef01da2c040548225160604cc71f8aeb19820b2c407422581522bcc57e81e70e1a183c339801315de2684270857f1aae2bda006c40b04f2147c02c801315de37ec1b2836315f600340238225160a03b458080a906f2178c71f8b02844b004c57781991a823302003c60f1942194c2e78361000e01b20d7c40b00b609d403c81af034a068c0cc8af915d62bbc0db828106fa102c11280ef01520a9c09885791606119426d8c3506c5089628f82099b922bca0d7c37d0152102c02d827500f21a742e782090a3e2bcc36181ae841301e413a840b00b602a42f286530d3a173c1be873d0d9d06de19180a9065e2bbc0cc8c990571048e13f82a507fa105c0918aff19de194434a81b715ea09d429a8576836f105c57f8cef0ca6175c1be80a904a206be5cb8af0835b2bd40f2819184ea2362091c0a900e2048c536837d1c762bcc13f86c304361bbc10a82a515e22bd420b81e5047a00e45848aff04ea14d41128ced0c29048e038801315de2aec6718aff082e33dc71e40ed9a322bf40098aef082603b40918b031c7e13bc22281ad00262bbc2c78af701b62c24137840b196e2bc42bc80ed00b60174038819115e627e457a8079047e331a0c8c58f15ee2c241378cb715e203b40c841ad882603b40918b0309de111468c8afd00262bbc02e8071160e0fcc0648b090a3206b457b8d21052e371c57c41ad882603b40918b0309de11144f9856103570a242c9412381da104c68c8afd00e232dc578812315ee355c55d8afb19ee0cec1b98af313ce2c22091cc7f024506460098aef065a079c06d805d00e21c343058cc90bfe18943a5829115ea372c6e284d915f2065c0e341239a322bf457d8373051232dc57880ed08260174038812313f2097457a412393422c22090c07104ce09bc7238af681ef324433f40bd991a2bc2054c0d901ba2d8a038c07115fa03141b6407180e22bcc05e8aeb036a2be413b80a9160206a457780dd01ee29b41be83fd0e7602a458080bd15d606a457780dd035e2bb403b819100e22bcc02c81b515f209dc0db8b0501ee29b41be83ff0af2147408ec531160d03de05e8aeb026602a458080bd15d606a457781b7160a137c581850106f2119450440bd81522c041fe807115e6064405e8aef01ba04742348b05037206cc57c8aed01ee09dc1668d42823b02a458080bd15de03741fe811d15f206c4576876100e22bcc1358af7023a2be40548b01017a2bbc1fe80dd0daa29b40388af30bc22bc41658122823b02a458080bd15de0ff406e86d514da02c408e40bd81522c041fe807115e6004c0d381ad035629b45768b0515f2036423486ec815302f40548a6d016231fc65986e7015229b40588cb3017a35ec5af40bd815229b40098aef00e22bcc0908af704d6036c05e4121818a02c4061858f054a111460a8b5e817b01c45798327160a02f4104807700122bb40d781b115d62be413d82cd02410c9e19381b715d50c9e0d98aed03722be40388af3059a3354090c5ed00e22bcc0548a6d196e0482104c0a914da32dc578807115e601640c880ab0bc6311c648832704122baa193c07115e606d457c82c70df108260548a6d196e2bc40388af300b2064413d80f70362082457c427b80e22bcc0c88d32815301c4579827b15f206d40d88aeb15da02a46238d16815302a4583827b15f206e458281b103562bbc06a80bd15da01dc0388af300b206442e98cdf15e202ac0388af3018609c4135874284f702a4583807115e6064406280b104ee09ec57581af036e06a45768b0515de01dc06a8b4f15ee163c1938a3b0bf6071c26c8444947701c45798059032228ea5a7c27b15d606a457780d5035e2bb403b81b7160a064406280b106522d3c0e384d9088a01c4579827700b206442bc8c0b161236ec3104b4f84f62bac0d48aef01aa06bc5768077036e2c140388af304ee01640c885fb147702f434e427b80e22bcc1668277032228ec13d8aef01aa343251dc5ef192201c457982cd01522c1c0c880c30ece342c67e80d715e21d0e57a8af705df094466e40a980e22bcc05480d515de06a40d381ab15d62bb457c82cd04f6344c62380050ba60bba054c0a900e22bcc0c8874315fa14741c18a3b04ee2be45a78c9300dd1d0e1b38aff00f601c457980a903221d0c58440a981522c2265ec5cf00dd02a605180a900e22bcc0c8840d160a06dc0dc8cf515f1328e06d80d716c72bbc0098a6c969f06440da81b10372) (q (ReplayFast.packedGroup 6 0xfcc67b8af7161215f42038da68017067457e85c91612003c0058b05004203e457680f515ee30e4580819d15fa0534579851f023e055c07f8aeb06c6053c0ca8aef0026131a07ac19d15fa0534579851f00162c14007811f02ae03fc57583630042009c0a7819515de004c6248a6d1c3a2c02007c157029a2bcc0ce8afd01fe2bac1b182db01ea2c2428f800f15f20a041428af715ea313c3028b010c1e194c6ee8dfb15fe309c57d40f5818e055c0a68af300162c140ce8afd01fe2bac07a809f0152328c5808af7078a09f40928b0915ea17bc28f80f685b72c2416d80f915da002c582849b15fe122c0ab814d15e6067457e80ff15d60d8c28f800f07522be429a828515e90b6e063815700162c1407f8aeb01ea027c0548ca316022bdc1e2827d024a2c2457a85e90cb60b6a0abc14d15e6002c582819d15fa03fc575807108ce2c0c0ab80a91946047c5808af7018e13bc1e2827d09ae2c2457a851f0cfe1dac16d4157833a2bf407f8aeb08ce2c0c0a68af300162c1407c8aed06c6008401383ff032a06845778af9002629b4584815718922c047158c1082af13c405980c718820c640ab8e0087ff03fc575814d15e60b2c58480ff15d60d8c07a876f033a2bf40a68af30a3e1c920a6c00b160a0ffc1418af5161201e41b1827f15ee328c07f8aeb00ae0a1c57c81a10bca198c16d869d0bf6031c038814d15de0ca40d084d709b2071a16dc0f915da067457e848b09362ffc57f414d87fe0a0c57a807906c609fc57b8ca301fe2bac02b828715f206842f286631612031c0058b0501f22bb40ce8afd05b6119c58184f1029a310457f848b17fd0b6e1ff827f15ee328c07f8aeb050e2be40d0828315ea01e41b180f5195d053620b8d1a823f00840138071019602a406484131601002e0058af3023e0a1c1ff411f80162bcc01685f315f2067457e80f501fe2bac08f89f70bd6002c57981a300ae00b41398a4315e9002e24682db15ee067457e8b090a3e053407f8aeb034611a41b180f50c2a002c31a414d833a2bf407f8aeb01ea09f41408af515f20b340a689f685b72c2465180ff15d6068c0ce8afd08d20d8c28f814f9ade28d41b240f99612130c57980ff15d6066c0ce8afd06c6147c205864101f22bdc65185ed059a10ac57c40f98c82031c0ce8afd09862bcc28f80ff15d6066c07a807104fa0a0457a8af903d6392c16d82cd01f2119c37585ed160a2c0c30380a90be22c045b7814e8c83067457e84c315e6147c07f8aeb0c820b2c30a464181fe2bac2618af3059617b230ac19d15fa03fc57580f50042009c03880cb015203245808413081e2c143748afe898700b426185f39946084c57b44c38be603fc57583ff050e2be416484c28be7067471c45ed833a2bf420584c381fe2bac03b819b01ea0d8c3b7411b82362bba246c0ff05962baa215c281050a2bdc57a8ca316190f1607f8aeb0042009c03883c4833b00bc0ce836e878b34840798af919ee0b345794369807602a432e842b15fe0f1c37e419d833a03fc575802d018e0854113c2cb15e506761b48419160a03fc57583f90346104458080a901ea0d8c20a8aff00f61dba0a6c5ed0cfd047e59f80ff961203fc303811f033a2bdc13f8af305022be413e8af509862bf416386ea81ff03fc576811f033a2bdc1408af904fa2bd416d827f15e607ac0a680c706c603d40178cc30be2089c0a785330a6a122c1e28afe833b047c063802f033a03fc576811f091a2bcc1438af905062bd416d814d194601dc1b185f314da015420580ab0c7e0c9418645f3823e02cc00c8c368987047c0638368895700ec06f448d805e1b5402c8ca3029a047c07f8aed00ee0d8c01785e31922123457c814d01fe2bb403b811f018e00bc1b786e6891b031c1428af503d61c340cec36f15f9053608f80c701fe2bb41b1802f013e064c0ce8aef15f2004c1438b0914da2bcc1b78afd18220e04717411f823e130c57e411f823e2bfc5848027004201c424680c90196053457c83ff15e6016407f8aed00ee0d8c017851f0816185457781930bc616f434a84ab0a6615da08fcb09004e0084038848d0192032c0a68af907fe2bcc02c80ff15da01dc1b180f5005a101c2618afd0a3e185457781930156178c2de8b0d0be61a545828af50e02047c2bb46158196004c59b84c79c56304453644c386d2123630a84c315ea03fc57684c715fa106420a8b05094a2bfc584848d0a6a37e443844c78c822c041ff8af30c2a130c57a8b0903d60fe407f8aed06c61c3428f860f161a194c0cf84c7160a0cfc20b8afe8c8318542618af507f20ffc57980ff15da0d8c208841315fa2c24582851f033e2c3230ac3ff01fe02a45808413081e129457680a91602103c57f8413160a12345848af301522c042088afd0a3e21ba261c3f907fe2bcc07f8aed06c6130c0cf8193160a2bbc20c841300262c2457e8b0114da147c715873a89870fe41ff8af300b203fc576807706c6178c6608c910c9a2c242618415081e2bf4580851f1c46131e1fc83610d9e0de47198a6c898703fc576807706c60fe41ff8af300b202ac2f9814d15f203d40168aff1bf208ec16c87010b7a2c12255c3c5077e12ac24f414d81fe2bb40ce830507fe2bcc1b180f50042009c01680711612185406580a901922c042088413081e2bf45828aff0a3e) (ReplayFast.packedGroup 6 0x15c2dc826280af000c00883f9018e2c1c0068a6d054a2c242bc858f160202a41be85c10ebe1c3457986c315e200e459a80470b9e175c324867319de10bc57f8417160a137c2348e3115dd001e1fc8afd001a29b40088007160202a41be85c10ebe2c243868af300ae2bfc20b8b05035e2bd412985ba80af0fe457e8011001a29b40038b0106fa02a43af85c116121c345798003160e0e6c20d81230b1616ea003c00300220fe406380c101762c1c0068a6d00e2163c683840f16120a945828aff000e00ec01c80bc800f08f40038af300ae2bc41128af50a6a1b32003c0070b9e333403540578e72180c02b4007867e001c1b2864b198601ae109821b0359001e0068a6d08d22bac0038c9d15dd015e11e81e703ed011e1be8e2c802337245798003160e0044584851f15fa0d9c0238b010b1e37446168411054600846ad404780222c246e48af30a3e2bf41b38aff080e01ec0318279001a29b402a80710152011c13e85db05420a9c20c82510af22c14578803900ae2c0c643805b8332068c577813115d5015e1c984db1a6e38b2023cb091b922bcc28f8afd06ce2bfc0068a6d15ea0284009c535083a101c01d8389168e0382008cdc915e6000c58380130af2163c14b829b16122c0413c851f15fa02a403882b906460034536805500220d9c20c8aff160a01ec0db8af9034a02ac2f2863f0c860c342b98da705b214cc4ae8af48027000c08e401180c60324015836e8007082462a8003001a29b40318afd07061d6a001c20916120fcc0068a6d00e209e400185db01922bd407c86051942173c0098afd08160042009c00d14da081c0068a6d095601a2001c27907e600345368071018e0fe4001801115fa1b6c20c841516022c1457f857b072a01ac177819f034a07ac5768af915ea0b946e781e715e100461c1873a80070034536801100050036584800d160e004c28c8afd0a362bcc02380b314520852023c00d160e004c28c8afd0a3604ba009c04716020034583801315fa31fc57d83751095011e0098afd001a2c1c2968af701d615ec6aa820c8027011c0068b0708222c042bd801315de106458284111602137c006887f10ea358427f4047801a2c1c1f98071008e2bcc02b8af701d633da02bc04715e62c2c0098aef00ae2c1448b8af9032e0ca40768b0108020034583857d05122c042cb872d0e562a3202bc00d160e15f41f9812100262bbc02b891715f1015e2068e111815011e0068b0707e604840098aef008e2c140cc805715f2047c57b8ca30afa016c605411f808e2c140098aef033210340068b0707e6048402e807101d6176c57a8605161a183c054864316021ad45164057881a003458383f300262bbc0388c5115ee0a047234047801a2c1c1f9812100262bbc0388047014e065c0c98af915da37f42b84047801a2c1c1f9812100ae2bdc651857d008e016e02c800d160e0fcc02e800b0c4a18846648d6d04161ce457f81e515e20d14022803280af003458383f30242017403880eb0bb6391c57a828115f20b1c302860b0c7e181c32d80eb001601c4622831115da0b640b3848b09362bfc2038c531801011e65180131c0d0036584800d15ee27ec0238b010152004c57780ff15d6065402b84010afe049457e805b16061384233867080b72bf40238b0100b6047a092c0471602003457b801315de03fc5758195065a346458284df024a1804099c627139500360098aef008e2c0405480ff15d6065402b80eb161210042f08c3715e200740a0800d15fa392457982cb04f2349437c400d808e2c041ad805b0019011e0238af70b1e14c2023cbf113f6328c58480ff15d6004c57780ed160a10340ca8afd185211a400d804707e22bec6fd821715e504966518e3681ff002c038812680b70d6c07f8af71b7e016a07fc0eb13b9016e57e801315de338c57f80830afe09bc02e83fd00b602a403880ff0c4e04cc5758195065a178c39683e10e2903fe00980fe823f2bf4051caf301462bc40f38b091c3a1c345368cc90026189407fcaef065a272a051c6a3161102863ea8afa80db00e41378ca3182201a457985cf00c23334038826f1b86304457a89f915e5019657a8dd915d900d63068a6c8043110c25884448023017c0328ca315ee02a4580807107e603e436d802116122bf4328851907061a9400880351605004606a830a800f1194717400387e6328c57b80a9160201c403280f90db62bf41c180a301422bac0018469160a341c0308af30a3a0b2c003820e80072bac1f98ca315ee02a4580807100ca03e436d8afd0706028c04f80a100062c14683806115e61474008892906c1000e57583f319462bdc0548b0100e2019407c86db15fa0e0c05180030042375c030851d15e5000e1c1864f0ca6311c2eb8b53000601b207cca6d19462bdc051827f04fa2c245798af50a36181407c8afd0706001a07cca6d19462bdc13f8af31612146c13e8af50c0a183c35380d515de03fc09880f881ff2bac6518af704fe2bcc584851b04fa2bd43028ca10b9e182c623828115f202a45808d59000601b41c78c2d15f503e658185a9072e14ba010c071019602a458083f319462bdc58486db01922bf42078021067e2bfa07ac21b01ea2bd207bc327042903d61438ccd0a6a03d46e1817a81eb372457b402187063702007c07100c227e457a85cf0cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2d285108017154c2b585050a710026072804b0132307c662400587be3632001c2c7061d00060018af3000232fc70740038386000600180011c8603fc575800d0235000607f8aeb001e004c001800f00a6173c66680ff15d6066c576800900022bcc002802115ee032c059800d14da002c038803515ea00446418af0806b37640ec8db6802307a45bb400f8012000457980050006032c0068a6d00aa00446434005801601c403c807b00ee2bd457f8aed03e20b946da8e0b02ce157424c85ba8003002407f8aeb0006032c0068a6d00aa297c530803515ee003c19180010b9e174c2ea80470bfe189c577828d052206546f185530d3a0c0c03b8e088003000c065800d14da019c02980010009011e65085e701fe2bac001800b03b234c468b8064801f00d457b800901fe2bac001800d14da011c002819515de2cdc02985d70ce6015c0078afc80af000c07f8aeb032a2bbc59b81a3160a066c57680b5001a29b402b8c2b15f639041b44057800603fc575819515de2cdc0d18b05001a29b41c48df315f5014e00180ff15d606545778b3703462c14065800d14da267c0378afb1c5637cc57e4005806a2bdc07f8aeb0006032c05a800d14da015434e8cc1190e231c2e78cc9000a01bc105835d0489011e03c80771c4d00d607f8aeb0006032c0068a6d01de2bbc0ca8d0c804303fc575800301de2bbc0ca80f31602032c05a800d14da015434e8c870b9e00ec0378afb06fa30ac57e40098006032c0068a6d01fe2bac57c81a100121d9c5794009801a29b4004801180722bc40f6800301660852004c0ff15d62be40d0800d14da015400180cb190e2be407f8aeb000200243198003019600340338a6c800f11ec24089d680070034536800300222bf401a8b010042001c20c8b05161206640d18aef15d604c4581839309b637d2003c01115fa001c579802101fe2bac0d08af900e2018c6e28af5008e173c6508d30808f00d4580801115fa00345368cab01bd00d600884fb15f9004e0ca8aee8023002c0388011014e004a008c00b00e238a40088007044d00460038af300222c0471d800d14da000c135820f0c1e190c0108ca316121cec1c08b031c422bbc0988aeb03462c1461d85790ae9008600580710027049c001800715e6003401a40118006001c051400f9c3a2c22003c00d14da000c651801104ce2c241418af5050e2be40078b0100262bf41be800715e214b4583850915f600ec006802114d9004e0078b0100220a0c57a8b09018e00345368c2b15f60d9c0098afe8043011c2ea83250265001e03c8055007208fc0f480690b9e175466686271b863344003828d061215b434e400f80220a0c57a8b090006328c0068a6d00422c1c2be800f15e2352c00385330a6a189457f85d11676358c57d400f96120084583800d14da018400581ed001e283457d838f06ce212c28c8afc801f07b4001800d14da00441418af51612031c05c806100162bfc29a800f1ac62bec029803306822bf42a38383109900860108d0115f9008600882830042015c57f8a2f1675015e008828315ea2c2429a802108160a1c57c80c70006328c144800d14da142457886110c2e01b4194857901422bba010c00d14da2bec1bb801105062bd400182891b3a0974578401180c201c40088b0119622bfc02b802115f9015e0088b0100c201c420880c900563092010c01116020184038839b00422c1420989f901922bd4584853500ae104c0068a6d088a391438c405787e62c1c2c485430e510086001800d14da00841c08b031612016c1378ca3001a29b402a8d6d0b9e088a010c40300f6000c651800d14da2c2413780210392177a010c00d14da069457c80f51979004607b8afd00060a240068a6d1bbe2bc401c80470baa189c1478b08800f09a4712400395ee08240108b0115ee001c0318011001a29b4038805715e2000c57a86050c0e328466185cf0152030457f808301920a045848af9080209ea060c05715e2000c57a8af7002218143038cc31942173c05480211602001c031800d14da01c41fd827b15f20a0439380c8815307ac138807900422c0457b8007001a29b402a80c707f2106420a827b160a2bfc5848af9032206dc66d400380422c0457b800700c6000c583800d14da01c42ed806b0a1210542bc8afb15fe00ec1c4865c80af00845808af70022015c2e78ca10e722c2202bc00d14da02a466f402195ee000c583858f000e1044584807100c6176c57a8275004237441e380110b760f6c1f28aff15f6101c29a833d074e198434a8576800f00440018b0715fa001c02b858f1612110c01080bd01820a941e3840b001a29b413e8af50b760f6c1f28aff15f614d41bb83a719f60d82060c33f0676084457f40bd8886008461e40a1801a29b41c0844509f22c0a02bcafd00222c0402b8aff001a29b467786530bae0df4054806e80d709f46254057800e01c40418cf715e62c040608afc800f2bf40018b07018e001c2dc805700d633845848b010142098c579406b802201ac57980bd1602030658480a184f2028205ec00d14da02f457780d507f2031c06080bb00aa002c0388d07081e070c5848b0515fe066403d8cc10c9a30cc6ee40bd8646031c06080bb00e20cbc57c8277058e3074305863f161202845808d07160a069418740a1801a29b40548e1680d7) (ReplayFast.packedGroup 6 0x10aa13ec4d10b7d072e0798c84814312fc63a405d82b20c5c19b81cb0ed216fc209822719e101161c1831700e60a9c17482bf1b7232544bb82c104a201140f7827d039a077408480a1006608d41dd805c82a7132c6f6409b81ca026a02ec05d02a5068602e81a0808f0174023445580ba32c2222c05d1419110e02e895a885701744c7441580ba22da208c05d12850c4e02e831287c301741f0440b80ba1772204c05d0bb5100e02e8dc4852b017414a440180ba30e21ffc05d1a0d0ff602e8c6887e3017461140c980ba0322019c05d00650f9e424884c831b112423b818c87cb349c04d80e50b290f7e26585bf134e36dc4b843db9a9a12821e5c29b0ac216542dd83d90a7d0f16179879c85bb0bd416e43a98aae14fa1b4c4770b99012604e82b1009211821b0c559092a37e21afc5310a890d3e25385570b75003e00781af905e20441698850806b00d429f400f869e16b42d7835f001e132c2678361141d003e1a785af035e28444bb8c57130e003c168891e835f0d7c1a784d3035e0d8602e831700e632544bb8dd5045e0a9a0d7c1af06be12f41a785ad1426286c65389db088d06be1af834f062e16b40d78361143506be02e835f09aa134c1a7831700e606bc1b443758aae164a1b4c5ad06c2285c2928a1886c30d3c2ac85bb092e0ba21afcded069d0d4e14f81dd066d0d3e2d888268287159461f40f981f229da05fc377173902be282852080bb1cbc02e8523015e1c8438e847b0b561b4433b835302020d7c08a8704815f0174291872f075204041b4847106ea1c7408f871a80c7166c2e6405f8892069a02ec72f13e20b7c0a18c7106d21c8402f805d017e02bc031871b09020a946c087170d96244c1f1894c85bf07fc647414388e21c141a7836102860ea41ba810502020c141c1871b0e3a1c2c378870f06be112415782f70b6219d40d386230a920b7c2dd814b094e1c7a0a1c489022a0d4a02fc34f00be107439781430e421c5c2428339037613a434c86d318fa1c8a1d6c5651825017e02f8353858227c202fc05f022a27c202fc06300ba1cbc02f810106a6050c39084890e2e008436583470a461c6c22a86770da216aa0a1c6f3069d017e02e805f075212240a143a9869e017c02e81df02790e9e0ea8338874b15347024383858204dc4bb4121889204821c0c37717150d861a7805f00ba07541b04375890e0da61a7805f00ba077c0a24365895211821b1c56b100d024e2a78092849f0bc41274361821e04f21afc71d0bee1c6a1a9c353090611f43b143538eae11dc3a9434f8e261cbc169870a868b152c2b5858286830bd417b8794847f08fc57189d117d108fe58b823f15b501066dc8040867f15941a8850c81d303a409d8d5508c50cee0f6850e864f0ccc17543258af616045e043118296213a187c401081a101c5f7430d86ea1cca132c5e104ca0ce2185cbdd17d60dc45fa430980ee32e203cc07900ea01ec592420b80ee082a183c817106a0b4c436400d85ee003207bc7770f0e0b4c3bd408b811603dc58883cf16cd0bbe23b848110d10b961fe840107f62f8a145c8850fe20a2c42042db88ee1fda15ec0c50779066e17b82f30f51064e21e859482df05bc0c9819b16a105be0b78b4c832b31cc54d8195150d0ae642e808d0f090a9e18b82e685470bcc3c6428f97ee15f45de41a9836a06a419a894a851b03cc222428780f201d4591428381aa033458d427b88ea317c4f4839884d3154436f41b388f2113425f868682c714c46cd40a78366058a006c44b029616c40068d8909ba029a133c4250b0d09960748cb284c70d1c091425d8a96201a129c02f003a0462028cc5d00a1093e1838b148493201c3db81071375091631582bc848303fc251423f86f6303a068c0d1048108e62a78248844f155c48842078186081a112c56918dd088e25383ac842f0a6c51541e18ac609920bec4b103c102860be80a084271564286421180ea2c4a107c0e707cd08362d288a2830f16940c3420b88122452104c55f0f49081e18c863883ef129c49f41f18aae25ba0f4c0e31ad100d624d80348013095c00441e78bd633241af8d5283cb0dd46f040218042379c1c0837906e62b32010c02103ca0e341c28ad483cb2f3c1c98ac8804300845e841d9850e08620e4c4ad1b45070e2b38d44836f1b7c3118b14835f0c5c6348332835b0c5c70640658aa201920d3c5a51b11069668e845e834312cc6d88d90833b052c248419182021eea0bdc4b319ad05d618185530dc90596257893c82af13b46c0402180422f920a9c0c909a612742dc853e829f0c0c0468c17049d05362aa8d6682670ab417982bc825f0e7c3478536824b04541a74041808204f2091c5590a2504862d882af0d91047e22485cc823b04743c782f10f19047617d82f50f65046e18182f7116903fe0af81650366127207ccacd07962b2a07bc08b16c103d606b8c9d065a3412076c40f0779037e20283a4818301541358c868153158c4e7401383fe004a053c2f702e9028e07e8160814303f40d3816080e313340a9406f8ab61d92036c03118f208e2034c48118990196212858280c3191c2dd405b86a63192022c04f008a050a02bc4af0a05014e47088db084a2332023c083082e374a01ac1b30dc500866f3838915ad004e2b385128023039c04a400f834e0b0407e8d8a801b)) (q (ReplayFast.packedGroup 6 0x7d429882df0bbe1bcc1448045110a1fc4440800b1059177e132848902a20f9c29882df0b5a177c0dd888510ce1e1c42887f110f616941818e1e8bbf177c0da83308bbf0b7c0d445dd95ce34ac59c457f84a21d42162c1b50669010e1628043026a295c61b41a9828a06a46af428d83fe33742bf80c7075a0a322edcab715620dc4559420b94fe2a645518ae515ba2ba4069820a817f02fc1c4837d173502fe05f8ba28baf2c7c1c48b1c8bab29dc53e837114f114ae5578ab4838f03540e3423f8a5608fa2e6c8950b930e242cdc37716c9160e01d8b2c8aff03cc6a4428f851e2fe45df857f17e914f642f839f10e503ae379853d0bc203ac1628113186d16062108a32834f04046388a45034e01144e341a78b620bdc0d344738b02282c5028473142516062c08e1b08ea292a2c0ca37147d0f9e6c388dc869b149c2118325869209ea0fec5ad0a9631320ebc35118c905de017815e822f11ec626410f822e207c08b81fd07ce043c1a6814f060e11a423e8176821f055419281d70966043a271c54b0b050c9608b815518e2074c0aa8d87022e0c940a7817707cf153c3ee43bf80d22052192c3251b0e0d32192c5c906490d362c083be864b007c1f3411785a6045a161c349001d045e08b883c845310942a880650d7e37c42c384e304de066464d41fd9b0e05520bbc5ad1899045e1698116802707fc0bb81fd05860424009834d0066089411441178b5a053c08b859b0b9a0554192883f060e03dc419854b08ee31346c384f88b9b17342cd8897029e16ac368867708d20c1c41987c719f220c22e6c5cd02a9173e4a48c6d1c8e357a2e6c3250b37045c0a78155180a16ac3688d870b3515f62d6857c845308a4176c2ed1b26028a08bc11703ae12cc0aa810f821e063c0c48db91a8d171e27783f11af516a625981d70222121c33341178b5a053c08b8007107216ac36886770b52171c41980690a9e0bac16281ff0fc116a608b85ad0b520bac2e4c10f1b2d16a62da814f003e16a22e3c101021e0b444848dad1215045e08b82ea8b8b0f3c21645c18a6214522d4c83910661f8441282f500d1166e2d685a30ef615f43f045979906086c1734589811a108c1ea4345884e0d122c1c54d132d160617e82fb0f1515f62a78d6683a3129c0e844df8b4e137a2bdc5a70b890e0e18b838283db07b4498457788f631821f0c2f507c115d62d68806833b16c40ce457380aa321a2b8c3fb0cdd030606b80c08ad3152c355420d86920832097c54d025d09b606d826c800709dc001444396b6110a24dc49b06060bd43db449b91660bdc3c943bf8f560c0c44e424184820efc0628da90935156e0a78c4c8a8f27046264325822a264a18ac3150ef20c0c3ef428f864a0a3a2a1c5ad103d0aa62d885ad12d9095e12b82a88a7b077c08281b59abe06d40a2429d853a1e2417a87988a731e8c18188928a6f041c2fb452d8a96216a07dc14701f605120fec1fd02260b0a294c5b10b5a20a226ec4dd05a223a226ec97b05aa23ba266c30105fe1dca264c1b1095736a416044a189420bd417988868943226c17f88e288cf037421643e787ce0bec178889a87cf25a417a889c83a3074426643a3857e35dc173429d86060bdc444414f8922053c4b1814f09920e8c255801f1b0212b468f85a31086213442587e3104e0f9c11082f5053906ae1578466829f0e8c25084c9095614b42d1877d10861f8c2af800f0a46143c0fa81ab029d12364c5854f113d0e8e26484ab074612846c084b7096612b424688648957148c16f43a3874631c426443a3894214a443287ed10b20e8c43e84ab069216b42aa89b3089221aa255c7ed06061e0a250c56109920fcc291850f040607ec250802f08290e8e1c8838b0a5221f42d683a280bb0a6c02e425f8956097a246c529091a21f442c88a110dd136e26d84dc8993132428d8529143d038e07182608a5f09046cc452d8a5a22f42a688be8a5b153c2aa89fc808312dc08881d5031e01040c4452b967a171c564838715a9039e07380968a4308840468b248a3b300c41f451b85a2204228ccbad12a5144604681070001140e2cd844e89f30c0c17e87e0848b0c0412243e186060bfc3cc431585ee0bd43b94313862a0c4c0ee83e089e30ccc19a81cd07f913be1a68d7289c3012c027818e899313243fc44538a4a114a26fc3011ad5137644982f5060623fc00f87a289b70bfc17983011162007c3c844d7907e149441d44918ee214ac294887e85df0bbc24842398472187433d44cd899a13fa1d1c5a30a521fb43c183a310b113262948804898f280410a4007800e278c23b89d889871a7c63d44ab812e0982250c3f30a4600cc1a6875c887710ec21980c8891b14a443a411d8602041c0d34099823a123417b8303115d006600c8098893727ac20b8240828305040a280431851126624c82ff05e61f7a02bc48703be015a120c4a901fb090407e84a289331fd417a87da809b01340c7449190c211ec431448d85fa04721dac555029d088e264849d044637a41da83b90755122e2a887a6848b1124083824508a111a641782d310210eee2b08c6e85670eec29f41a1822a0aca0bdc1db0e7e06840bd42e3855e088417140358aae16fc01a82e888cf088429e42e3873e11340a582e30925073e26881ce81f303e4232ca8107920f3c53d43839a5e) (q (ReplayFast.packedGroup 6 0xedc29f428d944e14fa140cb870b7d09c62a08081056600ca12ac55704aa16544ab89a684d70c7c2014265886e10cc4d380c39b9a319c061876884ab03b46fc424b80220fb2070c42701c108ee2d785b112d60b4c4db42398aae0dd42c88957006203b20d4cda91aa22d7c4c14195832a06a445d41f79a2a07dc05141a9832a06a2108caa70417299c1c4838083ef030c11a8d9283a3286c4ff839f14210326046824a80e301c406441b991aa357a0d8c127027905be25989d480db01b40b741a985fa1e520d3c1a906fe069c5ed837917a906a6185830d17b20dec5e841a7870a0dcc5f4406180c203ca066cbfd0199065618182fb0f91060e2d785b1138505160e0814482df0ec469a4143884a368209bc55f0a25046e1a0811b0f7104b625d8d8082532fcc29a8bae823f031c05a82a4822f14f444140d18d963424007c0d1001e0e5c1c583911599022e08b808b06ee0e245e34117978a2b0c1be8bc281f31d645a18377168903be3aa8a8481a3003c068838d070a2b8a068cad107262f6a067c0cf0842109c42e40cf90f2108c42b400f801e033c1c3838915cd033e570838f17e9033650e89ff084a2852005cc770015025611d826081172b141b88ac6801731c40054067854a0c6419a40618596011644a85c90eda2a3a021c50b0b75008625a83f4801703440058021057e155c02281dd039a0b0402780430666150411384028087155c2a0808103de10240218414808b155c1608339066a013c2a0808103de373c20a831300870edc6fc402180420afa01bc5a5076900860228021006e002c16f81fb0ab2010c51282130ab2353c12a8544808703bc4c040378672010c07d80210016373c5ad85590b8e00da021c0210016122468886f31b9e156401bc5451a9d00860108333001607ec0ff850718ce1502010cdcf145e002a007cbdd17b20e54567400b81a2003c0058021039a07740ef89cd008600dc0058d8f06660a5c1d184ab08aa0ffc21d8d2d094a12ea021c00b001e0084197855f0b2500860058d7f0352002c19c8489001e008401bc55f0b2100862c68b58801f034415f82c1001e0ccc010804509910086005800f0de612240a883330672320c0ff850918b2060c094852318b614a418a8021109a1f8c428854f18990086191899d0af20ad427d811f00422a54165809480432ecc1358043006e160a007c2c100161b0c2c5829b0a460424010808b001e018409681a8801f04a400781df065e04dc0a88067131a227c3d68989130a123418181168117002c14d8c5b0042040414481f5109a1f8c4238845104e214411c85f68043002c14d8109052e35dc2c585df0042018419782e71405018619a814500c21222010c00b0b1e1b0c14d85090042162c1b385bb18b6348c66283ef06b6040414b8d770af20c8c15a808b039a077c1fe84bb08321292045c07907de051424484d909d6033402c808b032a050c07c80cf14e62ab4555830f01a610b2067c143032a016403c80cf05962a445498a97080a119a067c079019e1ebc599830f140e05b45bc408b87de069c165808b10be214c2368854819b0fbc0b780cd0a562a9453a8a9d01f21f2a066c5d7019a071c2fe85d11a55033e02c8195028606c40678a8915362aac0698308836306545398a7114de29f406e8308834f339416b86310ba634ac5908389164d03365bd838916fd0086005850902121b0c662858f0b160ad401084891b2a04b4066806183620182066c0f309b23224197829b052e35dc1918c5b0422348c06681950baa050c55380cf07f20ff40dc81d1034e082a066c0f3019a0b2c2e641a79aca0c3a067c0cf192d050e1388279157d0336079859b19ca033406a8b18823f165c55c406780ce0b2c1638b5c80cf2d5c5cc404381ae0a4465a80668017002c0218265001503ce05f85da81d70cbc0da400b81e603ac079800b0a620b0408485e7109a1b2c3ea847309de35cc0a78a31148a11fc52c40f3857e07fc08f847100161224379810503be0a0416082a5021202b407985c7119201144c1849b1382156c441411f8a1211c40058143034e053c24486f3020a0a04160810103fe0a9405a80f303ee282c08f8a0483ef0db411f41a788e2002c0ff87d7149e291446e8449034e0b020a1c4710016148c2ee84891b0e141c3798105198a0a3414082a518b20b040a180b1021223242dd81f7094e126c2a345dd8016213400581ff14ba1f5c522848911be1bcc662828d028628c42118349011a2caa29ac53517f113be5ee8ae712260e245fa843f09de30922cbcb9f06ee2e92068c2650085002e005804304ca002a04ac2d719ca18b45458ccb153d002e15f800b029e0c8c15a81ff03f6080c2f185310bca07340ee81df012a05440688bcb0bd217742cb85d3175618c416382d68bd30ad4361806b17562ebc1638ce481a32ce4191832f18b22efc5d780d1196a17722f3c43f1bd6171a2f2c1ff035306d40d483308bc707fc005847109121bcc0828281058231641528109015a02c429885c70bca142c2dd81f70bc517960ff84890de6041414082a503be03cc298850d0b7216f427f45e39192053c2d683151899166e16b86310ba6178c44a8cab0b35178e31885d30c5e17f431685e7150632945338cab16d9165e641821b0b2e085425580c7119e1e6c147882a8bbf18246fb400b857e) (ReplayFast.packedGroup 6 0x21400382d10ffa1dd43fd815b025a07a417b83030fea06b43ed41e985a2001c403854d0b5a02c4034814d176e077c0038805100e14142d689770ffe1fd422482af030e0d243fc412d810a24c42af800705a21ff43ba87fb02b6048c0d487f9025a1f6c181818d831a14fc0a6839b041906fe00386dc83530a6c0f0820f01ed06362af8a2f031a14fc14d8957069e068618b828082bb152c2a889948137201c36c869b0dae172c36885a30e061c1c3ba809b0ff615f4240806504ce1afc2b6856f037e06f4645412b92562eb449740cf878a23da061c8ed11e6239c4778807018623aa04dc8030f02215c26f8876810b056c04d8567010a07846bf81e90a250216095809b000e07c40a680850ace170421f88210fe6204c21285bb08ae116c5c982bb169102162b385c1068e001c05882d10b561fe43fd8809019e1b4436b85510cca172c1ea80850b0d026e095809b03510536448880281370a2404d815d000e056c05881f10136168c2d586d10db21a6c0d082d11036204c3bb87dd10221084046814d14c6163c53241a1900604b43fc87750ff6264445389db0fe90576003843f0162168c036819502ba0b44266881b10261ddc3ee8425011a298c6d0415d8ff605740d085c2835304ac00381a903e325941688c068353056c05881a905a2133440987dd0aaa325440685b1189906a600387db02b6001c058812d0eea0c0c62685b1192a1fd201ac31700690686211891912410576332815d04c615d43ed8775029a1fea095c4af02b6068402b848703be050463f812b08c506860b2848703be06e20cac82105a220220c6c2270ab22d6c07b819301f610ac26585be82bb1fec3ed87f90b121dd20adc00702a904b63fd85550fb5049628186b2806f048c4938036822b1af4089c39b1bf104266fc855901f616544a4870881f7309c6fc40c9915622a42a989ae8163148c6cd814e8147255c5174037945e37e411980c70e1100ce073834a802702c411640078016001a006c4130b7d001e003800d02b200346c280071afa003415f81ff0026316c0ae83f1021e07d401b855f006500de01b80071afa003415f81ff0026316c6dc815b014636044e7849709120324173831d01f6173c2ca40fb89860502064cc590b7d028e009810f057e07fc0038d7d001a316c0ae83f103ea00ce01984a9024900de009810f057e07fc00681f51b06157c0d08033910616b401b4013857e080c0fd800d0ab20b040848270801b31dc01980070026001c16082ed0146001c6be800d006615842dd874f19f20b04176822f1bf231e41ec83dd091216540918c6d0bc203ec1f8400d8066001c1608d7d001900ce6c380c90582045409682c1000e0bb401980a38cfa07da019c00705820bb410d81130212045408080c91afa36042ab8231045e0634019853f129625242048c6d068630c40518d1d1c8e10f417485910b7a148c2808471032a21440308822832b16ac3688677060e17dc322418d8aae16540c9843509da28bc13585be8193001c16082ed022a08740c6819504ca1fc4433878710e6217c14585a50b5e03220c6c2ed022a040410e818d057e07d40d486d1092216ac23484830c8906a6036861b0cee06a417d86bb057209320d4c7e90bee1f9a0c6c77b106e20d4418883b106620fc27c85af05b5060e025825681871414061400798ee001a07bc5570b29030e2b5839f084a15a204cc39b1a9d003608485310b8d001e6c3800b18e2003407b82c1000e0acc03782c6800f001c03782b2800f0404003826501320c1c0a8882d0186219a003c10f00de026416b8183000e135c62685b100c626d20c1c30718120b4c322880d018716c402f406d84aa1fbc2aa885c801b31c400680f700da0acc2af83a90186048c1eb848903e216544a58c6d1aae357a036c0f718e204b4006cc7101ee0b040808109030601b408783e7001901b65ad806d07e20afa0c1cc7101ee0b04080818304ca0036165800c830731c4087855902370d7c29f40f780160eb416080f70236129c6c081a88237043c08d40f7858203dc1ef81a881ef156416081150a7e03dc4d38285057a0a942df40f785820ad40fa811501ee060c01bc86710be0a2c3f880370f0d03de16082b503f6156429f8109088a084c2918115020203dc3f387eb0fd2112c1b440f78b4603dc183851d047605d40c68644856b042408a81130246058c49384110751046e08d82b485af14742a985510f810ad615a87f08597169443341ab8a9e06aa163ca2f1bf20af41dc82c68567043c294888310821fc42a782b2858f02cc22081f0857b37344988232856b21cc441878710da208c41682e310bd0ace4418867104620b411085a5058d0a9661781f08523148c109814e84fb0c6c13e4265854a23342a888e084ab154c2a887e4849f081c6e640c383f628bc12782910185093e12a8265134e07c46e6415b863e056a006c00d0566093c4dc400d83061b942db800d0dc1093e15e87c8801b19e4348863b0596093c16b800d056a0b7a127c7cf0fa236b43e9400d85ae0b7c006814b049e26b216fca491b5a294a16bca39147a279452042cb937a26fc6d689c4810b0a2404241a98996129c0d4849e858f0acc5a586de84730ea411c89a6857b27bc4f082b5801a27d2159c2fd05e21ee2142cc67050a0c8401882bc854b15542a98a328523)))) (q (q (ReplayFast.packedGroup 6 0x157c5ac408f850a092c554815715b2051c2848ac919f2140427e843d0966025c53c803d011e05145504147828e121c67c855f0a1e14340c9835903fa0a140058d7f1901061e15581868327254428741478abe33e40ab828509fa12bc12584b30a1a001c028814682af13440c982a30abe133c14a81570b29064e0fe82a30516157c0c98332854701fc0fe8c571a4509fe005868483db09fc0f6429d8036043a145c4cf09a20ff2144c20518850a160ef81fc849b01642164115822a144a00dccf9003503c6138816a8037006c0788d8109ea03da078c01b044e157c126828b050a0a24078840b145d0a2e27b8594851316fc142c24d0036157c2798594849b07f400d833884132b642028ad2803737e40fe829b041228bc00d8957062e020a104cdf9000e0a6c102855f041228bc1268cd88503252411340ed8aae03b45174271910221b41ae885082ff07bc70c8592803f007c0bf89d480e3053c223401980e2006211dc351052215dc11d841d0736318a135c55d0a7d098e258803680cf019c19c42399956339c11c408f82da023a12fc483108d095e25c8ade801312d40044099843a026424941678b4e059a128c0d50389037e43682d10ffd023e19e83cd01be1764047420d889a08320d7c251035e002c3fc42558ff2094628d8850849b0944517424183fe0baa076cdcf0b25020e2af82410b7e105c04182130b22164c38484d50885020e1208a2f010616fc076821b800e0c9a076c00704a2373c4a280ed16d2315c17540838482148c0038a2f0b7e105c1b380830abe144c01b870909aa132c10d83fd05d5086e1a3821b0b7e12f407b841d11022144411886d049a0d745fd89d30cae11ba126c85110da11e443d424b8abe092c2898c7f1aae1652125ccb70bc21652120c55f0b7e12542ce41fd800e0baa076c1ef12c609042ab8d1f03fa319c6c08007062e14fc2568c8101da0ef44a480f683fb369468f8963048237e400381fd0b7d090600f8946847711ec4b9423987f60f2421440138026234211bc4f5047d02ce0598d28841336ac1044231897a021a117c20310e508b626e888083e707cc44242298ace07e428940e381c6097a111c54b023902862d780a0841b12fc2474203906e0b5440041ed83da08520fec205144d07ee68c8367093907de2d784bf010d00264d2835100120fda0f9c83f05aa20220f4c9a5006d008e293802283cf1f5428640f9820e219a077c0f901dd061e23a8186835b1ed40d641d38336240c18087b88387070c44c82f51205070e17f82f31169008e0118344837f112415b805e830f11240c34023804602ba066c0cd14b6160450e4021896a092c01041b3883216fa0b3c5b105e61aca042c6d90d361b5c2e586d10cca35d41144019810a00640b341ad8f420bdc47d41a98ff60b4440941a185a20be20bbc1770c79064e0c98595086a0e0a0bbc2cd02ed021e2a88086833b16bc0d9419185ee067209ac33d0ae103a609a80e882ef09dc0f3416982ee0eaa0aec3a906ea155c14d8297053e164422a831b0b7e100426a8c57047104363cf899111f101c639f84b3044601c2026c10d0099049633b812482ab16c42d689ba825711242bd41158faa363420d40c38a5e366422e8343048102c62988c8e813712dc510401980321bd2042c1db09661682034c29d07c20c0415140419b0214c201bc085006e070c003815500d2026c0038085006e04ac020811502ba02c42d1881b032a207c40981d50b5a10944bb8339101a0a241798da08137001c042803700d204ac02081150ace02c42dd84ad018501a608a80370ace021400380b1024608ac04d8ceb068e074c0b4881b032a204c40688150aa216c4179806882d3159c67588e711da23cc07d85aa822b00dc2b380851a8a010416880070dba001c02082d1022a021401b810f02560b4c0b480b10b561b5c36c85cb0d36065440187fb0e061c1c114412b9ae2383410b8931062e247208ac0370ace02146a280070082026c0918347010a00dc16880b1037e16ac0e4812a81370214003809b02a9010601b856719d6021201bc085006e0454020810e822b02c40038115006e021400f819109420aa446183bf103506460428037022a001c05882d112ca007c168890102f707cc2d185ab0da212643594037810a05ec0038155010a15643a385bb006e05fe4bb817f18ad05ee2ac8d44822b06840588007010a0644087811502f611c40ed88c9035212842a18c4c835325dc08741158b520b44403810f02f611c4642828903b6232425981950b561b4436b86770d16172c2c3841d130604520d0c16f01090576271815d135d0636103823682571b4433b893b025603ec0c641158ff61ff408a88008323258c042418d8a322502096c88b05ea23e208ac92d0322380a04dc5591a8a026a07dc6d10cca045204dc1230ab21d1c07d853f02e2068401b4085810a026c40a809b000e02c40968163032a1ddc40f87f3060207f423b8816825b026c0ad8007016204b43bb881f10261fcc40e8301020e16b42a6850500d205340ef8977102e203422485f70af619d2096c0851262026c0ad8007024601440d482b1025a1ddc40985110fb904b62af88e70f2e239444383030aaa063204dc08502b6001c05882d10ffa04b40b18195176e15d42968775064616ac626809b05ee077c4bb87f4825b) (q (ReplayFast.packedGroup 6 0x217c08b88830a4220b2001c1af000e0bac1a980170abe006c24480030276073409887690b7e031c00681b3043216ec22b8061104601c440d40038036001c175855f091238341918def002e25dc1988dc90b1e00242df83e50496346405380290a12251410880f301161b140cb800302ee0112014c1e90a261e1c22c80f0804f037c40b401780fe14c40fe80170b7e134c2784017804e00ac05b80bb024e0dbc0fe80ad002e30dc05c8029042a01cc05d802b004e010405f800703aa00546c78119017a06bc03e835900c203bc37b8737020e1d1203fc041003212240a880c100fe02041f98073119e1c42060c0410032001c1758489017e073410d80c109a616fa060c36d07fa1e6c0d7800f1aae069a020c4a9000e0bac0fd80bf008203a434080190b7e134c278879b035e08fc2dd833f0a16156401b8883110221ec01d88230046037a020c4a9008101de00382eb017e07740a685bf00e306ec25e80471bf201dc03840bf800e0cd417540ab82460d1c089839c814b12140d7409f897e3034226835d08f21a3204bcddb0285007e3df801e8123158c14d80e31afd01d612e8074811f061419c400f8d961f54007405780f601dc0878471095e073c0d2805703be050203dc08f04be023c03d80071271023e23e81ae80f70b444cd407983421b7203bc1f118e20bba01dc03b000e07ca03ac19512cd01662d681aa80ab1694092403d8aa2099a01dc00b032a221201cc0ed1b3500c628283a4804b16bc0ba401983fa077c00c80310996054c25389830072127c2df831b0706057c0be802d004a36d45174039899616fc4c180190062072c1c140198062132c0a984a7018e02d406281df1306103c218801907b500c62538da2805f0d8c4b3402582d2353200dc55f1b06006a00eca1b06ba293a00dc01b0062043c00e801b0016201c2728030803b00bc0a3800712c600c42d186190a46055c67c8285003616ac36880390b6a00744c88301021e37b42da86770cca06b4067810d11fa0d240124039828e148c01880070b5a33e4626854d035100764b1878312c61df400e835d12c61dfa018c271003900be1258157050a11c40da85be804b15343588bad083a11c4280401d82ae051c012802f0b1e33e400d855f06d60db4018801d018e02d408a827f04820a82017c55f09f61652012c15719f2006c01283f9078201d2012c0250c32051c0ab8cf9050a006c2af857909b200ec27f859503da00f402c8039005e027c05f8be117ce36340478bd280732e8c5d080d9011e36345cd402f80aa00bc2848d8d17222e2401c80d50e6215ca017c4d9005e2e2c5c280d9011d015613c8b4117c615fc499402f81aa015426c8077011e2f7c49983c3078215fc0c1802f018a2cc41438647038a05b45ba407789b22f3449983c3078215fc0c1802f018a2ca41438647038a05b45b84059807a33e430c855f007616540f6824b02ae0a1400d857909b22aa456c8add15a62b5455980bf1266363406e805904f215fc0c18ac914f20a1c2e2403d803633e401281168077051c0128cf9003627b42c7803b022e2ed201dc01b13da00940ab8cf90076045c5f0403b807a0154142824b028e163c01d801b13da107430c8cf9004a148c26c80bf022e2f8c13788670e62214442f834904f61314055403d8496051c00d89ed083a009430c852319f22b4c0e8853d146229141a4827b0f8500ee03b8aa901b62b02012c14702ae0a1401e802500f2163c03a803b00ef035c06a8b8280eb01d4202840d17c501d65f0840717d900ee67c8037004a01e403a81470b1e00f402a8157050a136401d8097171a2e9c5dc8c831792065c194826d0bf6071a01dccf9006e009403c8075007a13641428157028e14242c78091007615e406080a5017e2e3407a8bb880eb01d403d8077165e2dcc0738c6b0302096a060c0c10ae609e45dd40bf850a157c0cc819f03462dac5aa8ceb0381025e26c828519f2055c01b81470a1200f401280790b1e02446ce803b17422df45ca8ba900f606641378572812301545e68bd317622e145eb80db033209bc6b685fb065a071a03cc55f00f21652047ccab071234da03cc025007a051c67c80370a12006c26c857f0d8601e45a08ba1174608e45cd40798af20a140a38cf9006e142401e8025003615fc0c18283011e13640ab8091033201e2048cbd317c208e45f3408f84162e245c28b81171e04d45c5407982ae00940a3808f050a00f467c803703060a0c00d857f00f20154284857909b21a743368091041610bc5c54091850a00f467c803703060a0c02a8025003615fc03c8157011e1a742fd84d9038e0c8c14e408f85ca248c5f34025807a01540a38cf9006e142430c824b02ae0a1400d855f09b227b448683c3078213fc30f857f03061b0c018802f003a031c05a80c507f20a1c13f82a10c8e07fc129802502d60c8412a808b041602fc13b819704a100f60a38cf9006e14241258157050a006c2af8aa915b22b240cc808f13da24341e183c115aa15fc0c186c30062007406380b515ba2af453c8ab304fe0a8413a803d079e016411e8090811f0a141258aa902ae2b640cc814719f200dc2848ac9003615e426c8ad3041201ec047858f0afe060c3618ad515ba2af453c84651566034c13a824c811f092c2af8ac10b2a33e401b824b15a60a1455480db011e) (ReplayFast.packedGroup 6 0xcc298800d0ace00ac01980b10012081c64f853f00fe368c5268ce9184e0f741de80b5074e12ec22b8c37001e06ba006c00d004a007c01b8017001212cc67587bf09c209f40098d9f1b6637a42de8cce801b007c01b80071902009400f801700360024003897700d200345178081029e015c2a3400d803e00dc0048dcd128e0c642ac800c804b077c00b401f875a005e0158017006a00240b1824f145d005e0a780570b561b4400b80090b46001c01282d11352010469f801f1186011a020c009004a0b444d48007029e015c2d586d10cee00442d1802b00d21acc0278776804b053c02b85ab0da2004400485a3000e22e4012802b00d2016c3594025800e002445c8057029e34fc00f817a802f015c0a780090b46001c0208017054e27042d586d10dae172c0218d3f1192011c16880251006201c0ca8c4d0ad60194096404789421aca021c9c100ae053c03480428083053c003803703d234fc0158069008d005e1038d768027062c357818e801b0a342df4009801200642448013001a01043a3802b00ae148c0048007002e14c40198069189a16ac3688677009e012a02dc5a3100e288c2a78505110e222444781211119013e013804f100e153c3ed404f8a6e232a025c8f1100e153c3c4404780ae005c021c0431899005e2d885ad02aa09240314013802614c40064013806600d2006c0190012001c03c804100120034009814e801b0104004800d002714fc1d98958801b005c4ba8225006e011c10080410e8e0024006804b002603aa025c26101ce340c06881ae808f00ac48e8002802f010400b83170b76315c24b85be802f01043a38009000e29ac0108017008701d416880c8808315640a780570aca00dc2838a6b0ace15240204017800e01a400b404180ae001c01584990ab500260f48043008212a46d180090a61010e25483170b76142c1b28d9508b9010600c84a91b46002419f843f03d2010402380c300860d9409c80fd03c608fc0d740478426010e254804303d101063a3850b12f900e60fe80339c1a00cc18b804e8067383418b856705361654020829b00362b7c2b38d451c1a040c1038033008e00e464f404783c2083c03b40418536006c023805d00820cca023c01b040e2b7c14d8dff0ace12ec1e5817107c610ec1f48229008e0252020c04f06322b7c14d805b04ae0104025808f0695016e18d831915be0a6c6ff801b0ace12ec21d8594809f0c6456f829b01520724112804f0066012c01cc227007100ce14d8033042d013e11281c901520c6414d80f70122012e48e8c9f1261010656f829b044e03dc01cccad1afd009601c8893045a259401280410a720bd400f88fe804b16bc2d8894f11fe0c5c01240419126257c2a985a30dca1b4c29d81ae8073200c449895f0aa6053c2ba84db014a3132016c0970915004e2f08012804306bc2af81e70eba00840088035003612240a88347000e00b40a7886d04e222044118867101629a45d28517030d00b65f58bab17f209c428f8a228043157c19d84c6802b06bc433886d10be235c13883248027355c28a401183fa00262af89cf0abe004c287801b1a8a00441a880351b1a001c0bf82a706ae0274004814f0071004e00d8c1b040e004c008855f1a8a00d4125801518ae16ec1538db908ae08d409f802d039a058200ac0350abe351460d801106a236341ab809d0a1207a400d818d0011004e008855f1a7500462af89cf006a157c00d820713be0a9c00d8207006a157c4ef8d45000e0054025850d0a46013c2ca8011002616fc18d843b0081004e2af801b05120084009404f809e0c6c001404f8abe143400d8207026e33740038c8106d6005401a83fd009e106c08187c4809f16f4001404b800e157c6a2801b040e00d44ef81370a1a10e4025852303ae01063e280090073053401381af00c2010440040358036001c5178039009e00d402d813719b23734523820680b7006c02780350496157c01c8d451bf228bc1a8808318ce00b43048dd900b624d42de89ea80b70cbc2dd845b0279013e01c804f06a2306c084404f8072001c6fc8205145e04dc1408cd9009e291c02d83bc807337e4517801b03fa00d401c813703de3734633820700de020a01cc01b16b637e40fe8035007228bc284808b01ee0a7c0518931075e10ac001408b87ae02cc4938232810315242a088c880ff08041aa803680fb006c298407b8c461a240a580991af101de1148123123901ce18087b080e30eb44cc40618aee08ec21081a8808f32a43a44045800e08ba020c2d1103100ae18b800280530764001402586c216fa011c0f91015005e0a7807b1899000e2df800705d6005c19a8333004a00344408293004e0774001803b10f6011c1358883004606ba00bc0250006001c1758017066a0ccc0e6811f0ed10096003810505d5003600382eb020a001c00181950b460bac6f78017029a0034013847b005216ac369802b05a220043ba80250fb500ae40c87dd004a1dda014c0070a4a288a006c00705d60ccc14980768007001c006800305d604140a68333052e0d4c2df824b00e206e2006c017000e0bac6c78105004e220443d8d810b7213c42df84170a7e220c28288731046202c2d382ab033a06ba001c00705d6009c00b80030abe006c0d78489067e164c0ae829700ee21cc440887b022e027a004c7870fe2))) (q (ReplayFast.packedGroup 6 0x1840088191006a003c01f40018072368c00d85a7000e009402881fd0646000c26c85b100c2004400086e50c5200240228033005e013c02580170266003404481670d82169c26c85b105b210fc02b848b010e06f40b684bd0982213c011801500be09cc52882c91aba0e6c1b3864d007a16145b281e50739002601285b100c2001c028801b0b4e004400184d900021b9431481670d2e002401f800b026604040b9805d08e2014c274400b80c2169c01285b10dbe188c0b386970006136400882431af205240b68015097a014c273400980c2001c01280510036169c2d880110006136400086e50c52059c360808d006a109400b813303ea091c2c280ab006e0072000c01b000e0094028800309b2018400881670caa0004021803f0012040402e801908e20d1c029800b00a900062d885a70d8e19a401c804909b20b6400080350012040400c834700a60f52004c5b10b4e16dc2fc84d902f2052400a84bd00a6015c65d40018072136400b83d300020e6c08580ff0011003e02b84bf089a37c434c868300aa0164235400b80b2003c02d4003802200ec001802d0061000e00580070062007c009801d004a004415680290042000c0158221060a306431b82dc806f15ac02a400b8062002c0168020801700c40038025003e0bac014800b004d005e370869b02020104370866b020200e402e846108e20d1c02983a107a205cc1cd80370462005a020c4250d7e02840204061802200a42a8803a808f014c023404180722c3a005c013089a0bcc005816f0082052c046807b0bea05e2015c0550ad60074517821d078e01b4009816f06220102012c0250055011e02b890e805b159c6d580048037001c00f400d805a0234023400b80c2006c005800d0081006e080801b12fe076c259806280c301840b24063867216ec072825900cd01862688101095e121c0d286fa80bf00e400b405d8072117a02dc399035d01661ae81ae80af11e40d740098946002201cc4a90011008e2d881b6802300e40088004801b00340114055801a2202029c00d01990146006819a809f0034029404b801a1cd2023c00d1331011600688cc808700345194041801a1e1a01fc00d0f9900de00687d2806b00343ec4033801a1e52018c00d10f500be00688e0805b0034456402b801a20b2014c00d10bd008600687f0803f0034405401d801a220a00cc3650011005e24e8008802b27ac004401380320022007c527035d002640c800f059e20dc0048872801f001c400400d8012056a002c005001e00342ac801b023500360068009021d0036006800500362212006c00500322954003800d0026220c00a8c151131005600280190f7a22040038015182a22b200ac50512360aac36486a1182a234c05788c08027220c0028019001a1ef444080071236202c282801914aa007c00c89ab115a26646d7807300250036002801914aa1ef4440801b000e246c11e800d11ea255401788070a0a0eb449b8031073e04bc35480590292240c62b892504d10036002801914aa2204003891b05fe003440f89ab00e2004e2b580310d5209a2006c2ff000a00643de8881001a001c48d82ab001e024c5188a4f143600741a6400f875a0012006c86700121912002c00f000a19140038151001e001400a80130da2003448d801710060084014855100aa0b0c3594029800e241a010c10f08a6258436b85cb01f600f41a4832b1209005e006800f000e0544002801500261b4433b8017089e11441a381070522001c002801305a2241c16a8741010a25e200bc4491189005600a800e801b003c0068015800a043c00381f3007200d2006c00702a2003c00280130da219dc087806f001a0d1c5d682028027167c116400d801a003c002810f00de0f1c2998151000e0a442d586d10cee1a2c46285f70e9a00fc0098577181a107c0704013801e0014022400d801e0014006400f800e202c43d8867002615e44408151000e246c00a800f002e21b41328449004a070c41686df136604ac1a3850505d6220c42f802d0a46084a00bc00f002a004c4338151000e005c0108025805607f2010c1d310be154443687870046017a00bc01500260544003891b002e0724436882d10e6217c17981f6802f003c00a80131102001c48d822b02b21ef4441856b0a0a005c00fc2ab0d721ab429e82e0802f268c4d5820d1331005600a800f8b3216cc00740158026219c2bc8151002a058c0fa886d10460aac1228016802b004c433857902a2005443688dd0892047400bcd3f0f0d005600988670af205446108015055602c40fa886d048a1e1a00ac9a313621ec42248222802700ec4118039006a00842918881000e246c155887b10da220c00a81af0a0a0eec0ce8872801f0544003891b05d600ac013882d10ce16c417981be801b001c4524009801e0034002807d1b460eb46d784af04c6004c001831b0ace25640fc891d0012005c0f381af046e0b1200bc00700a231740d84013801a368c002826300660c5c19b829900d60b9a007c1df0009002668785e1069500160068033000a14c45264005801a368c009800d006602c400285e101d6000a002c00d006600ac10f80291b46159c11e8009001e09842488531149a079c1f5843f145e015c00283330b7a106c009842b175e2eac5df828f0252032c0f586128027115c244400f801a) (q (ReplayFast.packedGroup 1 0x7f4000809b0006044400c84b703aa35140268db3074d000e00081fd0006004425b811103aa06240a484d9008d0006000844d000612fc00d85a7004a) (ReplayFast.packedGroup 0 0x28103000a000400380268003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21096 : (runProg 6 (evenMask 217) (s21096,get4 s21096 0) p21096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h100 h114 h119 h123 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s21096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5080 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z909 114),(R (R Z5663 u100 100) u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,(R u7 Z1987 7),Z3473⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5185 u20 20) u84 84) u115 115) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z6740,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2254,Z3716⟩,⟨⟨Z440,Z5336,Z440,Z440⟩,⟨(R u62 Z1519 62),Z6896,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2505 u128 128),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z687,(R (R Z5443 u91 91) u100 100),Z687,Z687⟩,⟨Z1827,Z7427,Z1827,Z1827⟩,Z2897,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5715 u124 124),Z1032,Z1032⟩,Z2041,Z3545⟩,⟨⟨(R u7 Z305 7),(R Z5211 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),Z6772,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2345 u125 125),Z3786⟩,⟨⟨(R Z517 u12 12),(R Z5356 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1600 u91 91),Z6974,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2634 u59 59),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5471 u91 91) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1885,Z7612,Z1885,Z1885⟩,(R (R u57 Z2948 57) u59 59),Z4942⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5125 u20 20) u84 84) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5772 u124 124),Z1079,Z1079⟩,(R Z2078 u100 100),Z3611⟩,⟨⟨(R u71 Z329 71),(R (R Z5256 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z6832,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2406,Z3827⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5379,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1689 65),Z7145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2767 u113 113) u119 119) u125 125),(R Z4317 u91 91)⟩,⟨⟨Z774,Z5562,Z774,Z774⟩,⟨Z1921,(R Z7729 u119 119),Z1921,Z1921⟩,Z3318,Z4983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z6031,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2187 u105 105) u122 122),Z3668⟩,⟨⟨(R u71 Z361 71),(R Z5310 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1471,Z6874,Z1471,Z1471⟩,Z2472,Z3874⟩,⟨⟨Z647,(R (R Z5410 u115 115) u124 124),Z647,Z647⟩,⟨Z1788,Z7266,Z1788,Z1788⟩,(R u126 Z2812 126),Z4540⟩,⟨⟨Z804,(R Z5615 u124 124),Z804,Z804⟩,⟨Z1959,Z7820,Z1959,Z1959⟩,Z3386,(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5085 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R Z5673 u100 100) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1995 7),Z3501⟩,⟨⟨Z262,Z5194,Z262,Z262⟩,⟨Z1182,Z6749,Z1182,Z1182⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3733⟩,⟨⟨(R u76 Z469 76),Z5342,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1556,(R Z6900 u119 119),Z1556,Z1556⟩,(R u114 Z2602 114),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R Z701 u94 94),(R (R Z5447 u91 91) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1831,Z7468,Z1831,Z1831⟩,Z2916,Z4921⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5111 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z5734,Z1054,Z1054⟩,Z2052,Z3566⟩,⟨⟨(R u7 Z316 7),(R Z5218 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u84 84),Z6786,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u126 Z2380 126),Z3801⟩,⟨⟨(R u76 Z573 76),(R (R Z5361 u100 100) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,Z7009,Z1614,Z1614⟩,Z2674,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5484 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1897,(R Z7617 u119 119),Z1897,Z1897⟩,(R u28 Z3091 28),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R (R Z5794 u107 107) u124 124),Z1098,Z1098⟩,(R u57 Z2086 57),Z3642⟩,⟨⟨(R u71 Z333 71),Z5264,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1347 28),Z6856,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2429,Z3835⟩,⟨⟨Z599,(R Z5387 u107 107),Z599,Z599⟩,⟨Z1723,Z7163,Z1723,Z1723⟩,Z2772,(R Z4340 u91 91)⟩,⟨⟨(R u76 Z785 76),(R Z5588 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1925,Z7779,Z1925,Z1925⟩,Z3328,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),Z6639,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2207,Z3675⟩,⟨⟨(R u71 Z365 71),(R Z5317 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z6882 u119 119),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3878⟩,⟨⟨Z652,(R Z5418 u91 91),Z652,Z652⟩,⟨(R (R Z1814 u100 100) u115 115),Z7294,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u126 Z2818 126),Z4576⟩,⟨⟨(R u1 Z817 1),Z5625,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,Z7825,Z1965,Z1965⟩,Z3424,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R Z5685 u100 100) u124 124),Z943,Z943⟩,(R u71 Z2010 71),Z3517⟩,⟨⟨Z270,Z5200,Z270,Z270⟩,⟨(R Z1207 u20 20),Z6758,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2318 u46 46),Z3739⟩,⟨⟨(R u76 Z479 76),(R Z5347 u115 115),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1579 u63 63),Z6911,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z705,(R Z5457 u91 91),Z705,Z705⟩,⟨Z1835,Z7546,Z1835,Z1835⟩,(R (R Z2925 u119 119) u128 128),(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5116 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z5748 u124 124),Z1067,Z1067⟩,Z2058,Z3585⟩,⟨⟨(R u71 Z320 71),(R Z5230 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),Z6810,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u126 Z2388 126),Z3808⟩,⟨⟨(R u76 Z579 76),Z5366,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7017,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),(R (R (R Z4183 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5504 u91 91) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z7705,Z1903,Z1903⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4964 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5819,Z1103,Z1103⟩,(R Z2159 u46 46),Z3649⟩,⟨⟨(R u7 Z337 7),(R Z5275 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1398 28),Z6861,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u127 Z2437 127),Z3859⟩,⟨⟨Z628,Z5393,Z628,Z628⟩,⟨(R u114 Z1755 114),Z7189,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u62 Z2786 62),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z794,Z5598,Z794,Z794⟩,⟨(R Z1945 u46 46),Z7799,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3353,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5168 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z6715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3691⟩,⟨⟨(R u71 Z369 71),(R Z5323 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1504 62),Z6887,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2487,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z658,(R Z5432 u91 91),Z658,Z658⟩,⟨Z1819,Z7370,Z1819,Z1819⟩,Z2848,Z4660⟩,⟨⟨(R u65 Z849 65),Z5634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,(R Z7836 u119 119),Z1973,Z1973⟩,Z3443,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5702 u100 100),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,(R u71 Z2021 71),Z3527⟩,⟨⟨Z296,(R Z5206 u124 124),Z296,Z296⟩,⟨Z1222,(R Z6763 u119 119),Z1222,Z1222⟩,Z2330,Z3760⟩,⟨⟨Z491,(R Z5352 u100 100),Z491,Z491⟩,⟨(R u127 Z1588 127),Z6934,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2619,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z5462 u91 91) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1839,Z7601,Z1839,Z1839⟩,(R u57 Z2942 57),Z4938⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5120 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R (R Z5759 u107 107) u124 124),Z1074,Z1074⟩,Z2071,Z3595⟩,⟨⟨(R u71 Z325 71),Z5240,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1299 28),Z6814,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u126 Z2394 126),Z3823⟩,⟨⟨(R u76 Z587 76),(R Z5373 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7032,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2741,Z4272⟩,⟨⟨(R u71 Z751 71),(R Z5519 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1911,Z7715,Z1911,Z1911⟩,(R u126 Z3207 126),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5143 u20 20) u84 84) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5848 u124 124),Z1118,Z1118⟩,Z2177,Z3661⟩,⟨⟨(R u7 Z341 7),Z5294,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z6866,Z1447,Z1447⟩,Z2454,Z3863⟩,⟨⟨Z635,Z5399,Z635,Z635⟩,⟨(R Z1760 u100 100),Z7232,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4484 u100 100)⟩,⟨⟨Z798,Z5610,Z798,Z798⟩,⟨Z1952,Z7808,Z1952,Z1952⟩,Z3372,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5175 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z6724,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2247,Z3710⟩,⟨⟨(R u1 Z398 1),Z5329,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1513 62),Z6892,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2498,Z4080⟩,⟨⟨(R Z677 u46 46),(R Z5436 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1823,(R Z7396 u119 119),Z1823,Z1823⟩,Z2878,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R u114 Z897 114),(R Z5648 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1977,(R Z7851 u119 119),Z1977,Z1977⟩,Z3458,(R (R (R Z5076 u20 20) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5081 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z910 114),(R Z5665 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,(R u7 Z1990 7),Z3489⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5188 u20 20) u84 84) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6741,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2256,Z3719⟩,⟨⟨Z447,(R Z5338 u124 124),Z447,Z447⟩,⟨(R u62 Z1520 62),Z6897,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2506 u128 128),(R (R Z4125 u20 20) u84 84)⟩,⟨⟨Z689,(R (R Z5444 u91 91) u100 100),Z689,Z689⟩,⟨Z1828,Z7437,Z1828,Z1828⟩,(R Z2899 u64 64),(R (R (R Z4916 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5100 u20 20) u84 84) u91 91) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5723 u107 107) u124 124),Z1044,Z1044⟩,Z2042,Z3546⟩,⟨⟨(R u7 Z306 7),(R Z5212 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),(R Z6778 u119 119),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R (R Z2346 u105 105) u125 125),Z3795⟩,⟨⟨(R Z518 u12 12),(R (R Z5358 u100 100) u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,Z6975,Z1606,Z1606⟩,Z2666,(R (R (R Z4170 u20 20) u84 84) u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,Z7613,Z1888,Z1888⟩,(R u62 (R u57 Z2966 57) 62),(R Z4947 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5781 u115 115) u124 124),Z1082,Z1082⟩,(R Z2079 u100 100),Z3613⟩,⟨⟨(R u71 Z330 71),Z5258,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z6848,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R Z2425 u63 63),Z3829⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5380 u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1692 65),Z7147,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2769 u119 119) u125 125),(R Z4328 u91 91)⟩,⟨⟨(R Z779 u12 12),(R Z5564 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1922,Z7769,Z1922,Z1922⟩,Z3319,Z4984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5150 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),Z6083,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2188 u122 122),Z3670⟩,⟨⟨(R u71 Z362 71),(R Z5313 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1472,Z6876,Z1472,Z1472⟩,(R (R Z2475 u46 46) u64 64),Z3875⟩,⟨⟨Z649,Z5412,Z649,Z649⟩,⟨Z1790,Z7267,Z1790,Z1790⟩,(R u126 Z2813 126),(R Z4554 u107 107)⟩,⟨⟨Z808,(R Z5618 u107 107),Z808,Z808⟩,⟨Z1961,(R Z7822 u119 119),Z1961,Z1961⟩,Z3388,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5086 u20 20) u84 84) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R Z5676 u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1996 7),Z3503⟩,⟨⟨Z264,Z5197,Z264,Z264⟩,⟨Z1197,Z6752,Z1197,Z1197⟩,Z2295,Z3735⟩,⟨⟨(R u76 Z470 76),(R Z5343 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1576 u63 63),Z6901,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u114 Z2605 114),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z702 u94 94),(R (R Z5450 u91 91) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1832,Z7469,Z1832,Z1832⟩,Z2917,(R Z4922 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5112 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R Z5736 u124 124),Z1058,Z1058⟩,Z2053,Z3570⟩,⟨⟨(R u7 Z317 7),(R Z5219 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z6788,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2382 126),Z3803⟩,⟨⟨(R u76 Z574 76),Z5363,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1617 28),Z7011,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2683,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z5486 u91 91) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1898,Z7628,Z1898,Z1898⟩,(R (R Z3092 u59 59) u64 64),(R Z4953 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5133 u20 20) u84 84) u100 100) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R Z5798 u107 107),Z1100,Z1100⟩,(R u57 Z2089 57),Z3644⟩,⟨⟨Z334,Z5265,Z334,Z334⟩,⟨(R u28 Z1349 28),Z6857,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u127 Z2430 127),Z3837⟩,⟨⟨Z609,(R (R Z5388 u107 107) u124 124),Z609,Z609⟩,⟨(R Z1735 u50 50),Z7174,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u62 Z2774 62),(R Z4344 u91 91)⟩,⟨⟨Z787,(R (R Z5589 u100 100) u107 107),Z787,Z787⟩,⟨Z1928,Z7792,Z1928,Z1928⟩,Z3335,Z5008⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z6695,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2210 u59 59),Z3677⟩,⟨⟨(R u71 Z366 71),(R Z5319 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6884,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2481,Z3879⟩,⟨⟨Z653,(R Z5423 u91 91),Z653,Z653⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7300,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z2826,(R Z4596 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5628,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z7828,Z1968,Z1968⟩,Z3425,(R (R Z5065 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5689 u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u71 Z2012 71),Z3519⟩,⟨⟨Z288,(R Z5203 u115 115),Z288,Z288⟩,⟨Z1210,Z6759,Z1210,Z1210⟩,(R Z2320 u46 46),Z3754⟩,⟨⟨(R u76 Z480 76),Z5348,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1581,Z6912,Z1581,Z1581⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z5459 u91 91) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,Z7557,Z1836,Z1836⟩,(R (R Z2926 u119 119) u128 128),Z4933⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5117 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5750 u124 124),Z1070,Z1070⟩,Z2059,Z3586⟩,⟨⟨(R u71 Z321 71),Z5231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),Z6811,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u126 Z2390 126),Z3818⟩,⟨⟨(R u76 Z581 76),Z5369,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7022,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2719,(R (R (R Z4184 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5506 u91 91) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z7708,Z1905,Z1905⟩,(R u62 Z3181 62),Z4966⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5138 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5821 u124 124),Z1106,Z1106⟩,(R Z2161 u46 46),Z3651⟩,⟨⟨(R u7 Z338 7),(R (R Z5283 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1401 28),Z6863,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u127 Z2441 127),Z3860⟩,⟨⟨Z629,Z5394,Z629,Z629⟩,⟨Z1756,Z7190,Z1756,Z1756⟩,(R u62 Z2787 62),(R Z4474 u100 100)⟩,⟨⟨(R u76 Z795 76),Z5601,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1948 u46 46),Z7800,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3355,(R Z5040 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5170 u20 20) u84 84) u124 124),Z194,Z194⟩,⟨(R u7 Z1143 7),Z6716,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2243,Z3696⟩,⟨⟨(R u71 Z370 71),(R Z5324 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1507 62),Z6888,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2489,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5433 u91 91),Z663,Z663⟩,⟨Z1820,Z7377,Z1820,Z1820⟩,(R Z2849 u63 63),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5635,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1974,Z7838,Z1974,Z1974⟩,Z3446,(R (R (R Z5073 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5703 u100 100) u124 124),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,(R Z2024 u119 119),Z3528⟩,⟨⟨Z297,(R Z5208 u91 91),Z297,Z297⟩,⟨Z1223,Z6764,Z1223,Z1223⟩,Z2336,Z3762⟩,⟨⟨Z493,(R Z5353 u100 100),Z493,Z493⟩,⟨(R u127 Z1589 127),Z6939,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2620,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5464 u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z7605,Z1871,Z1871⟩,(R u57 Z2943 57),Z4939⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5122 u20 20) u84 84) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z5764,Z1075,Z1075⟩,Z2072,Z3596⟩,⟨⟨(R u71 Z326 71),(R Z5245 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1302 28),(R Z6817 u119 119),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2396,Z3824⟩,⟨⟨(R u76 Z590 76),Z5375,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1663 1),Z7041,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2743,Z4276⟩,⟨⟨Z758,Z5547,Z758,Z758⟩,⟨Z1914,(R Z7717 u119 119),Z1914,Z1914⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5144 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5850 u124 124),Z1121,Z1121⟩,Z2180,Z3663⟩,⟨⟨(R u7 Z342 7),(R Z5296 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6867,Z1461,Z1461⟩,Z2459,Z3866⟩,⟨⟨Z641,Z5400,Z641,Z641⟩,⟨Z1765,Z7234,Z1765,Z1765⟩,(R u126 Z2806 126),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨Z800,(R Z5612 u115 115),Z800,Z800⟩,⟨Z1953,Z7810,Z1953,Z1953⟩,Z3382,(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5176 u20 20) u84 84) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z6725,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2248,Z3712⟩,⟨⟨(R u65 Z415 65),Z5330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),Z6893,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2501 u128 128),Z4092⟩,⟨⟨(R Z678 u46 46),(R (R Z5438 u91 91) u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1824,Z7415,Z1824,Z1824⟩,Z2884,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u114 Z899 114),(R Z5650 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u7 Z1981 7),Z3469,(R (R Z5077 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5083 u20 20) u84 84) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R Z5668 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1992 7),Z3498⟩,⟨⟨Z247,(R (R (R Z5190 u20 20) u84 84) u124 124),Z247,Z247⟩,⟨(R u71 Z1169 71),Z6743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3721⟩,⟨⟨Z458,(R Z5340 u100 100),Z458,Z458⟩,⟨Z1553,Z6898,Z1553,Z1553⟩,(R u57 Z2518 57),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z693,(R (R (R Z5445 u91 91) u100 100) u107 107),Z693,Z693⟩,⟨Z1829,Z7461,Z1829,Z1829⟩,(R Z2902 u64 64),(R (R Z4918 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5102 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5728,Z1046,Z1046⟩,Z2044,Z3547⟩,⟨⟨(R u7 Z314 7),(R Z5214 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),Z6780,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2347 u105 105) u125 125),Z3799⟩,⟨⟨Z519,(R Z5359 u100 100),Z519,Z519⟩,⟨(R u28 Z1611 28),Z6976,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2671,(R (R (R Z4171 u20 20) u84 84) u115 115)⟩,⟨⟨(R u7 Z725 7),(R Z5481 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,Z7614,Z1893,Z1893⟩,(R u62 (R u57 Z2971 57) 62),Z4948⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,(R Z5784 u124 124),Z1083,Z1083⟩,(R Z2081 u100 100),Z3620⟩,⟨⟨(R u71 Z331 71),Z5260,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6849,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2426 u63 63),Z3830⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5383 u107 107),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2770 u113 113) u125 125),(R Z4332 u91 91)⟩,⟨⟨(R Z780 u12 12),(R Z5570 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1923,Z7771,Z1923,Z1923⟩,Z3323,(R Z4986 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5152 u20 20) u84 84) u115 115),Z141,Z141⟩,⟨(R Z1128 u94 94),Z6095,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2194,Z3672⟩,⟨⟨(R u71 Z363 71),(R (R Z5315 u91 91) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R Z6877 u119 119),Z1487,Z1487⟩,(R (R Z2477 u46 46) u64 64),Z3876⟩,⟨⟨Z650,(R Z5413 u124 124),Z650,Z650⟩,⟨Z1791,Z7273,Z1791,Z1791⟩,(R u126 (R u114 Z2815 114) 126),Z4560⟩,⟨⟨Z811,(R Z5622 u107 107),Z811,Z811⟩,⟨Z1962,Z7823,Z1962,Z1962⟩,Z3390,(R (R Z5062 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5678 u100 100) u107 107) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1997 7),Z3505⟩,⟨⟨Z267,Z5198,Z267,Z267⟩,⟨(R Z1203 u20 20),Z6756,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2310,Z3737⟩,⟨⟨(R u76 Z477 76),Z5344,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1577 u63 63),Z6905,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5452 u91 91) u100 100) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1833,Z7471,Z1833,Z1833⟩,Z2920,Z4923⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5113 u20 20) u84 84) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R (R Z5745 u115 115) u124 124),Z1060,Z1060⟩,Z2054,Z3581⟩,⟨⟨(R u71 Z318 71),(R (R Z5220 u91 91) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z6792 u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2384 126),Z3805⟩,⟨⟨(R u76 Z576 76),(R Z5364 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1623 28),Z7012,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2689 u20 20) u50 50),(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5492 u91 91) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R Z7672 u119 119),Z1899,Z1899⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4954 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R (R Z5800 u107 107) u124 124),Z1101,Z1101⟩,(R u57 Z2095 57),Z3645⟩,⟨⟨(R u7 Z335 7),(R Z5266 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z6858,Z1358,Z1358⟩,Z2431,Z3840⟩,⟨⟨Z621,Z5390,Z621,Z621⟩,⟨(R u114 Z1744 114),Z7175,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u62 Z2780 62),(R Z4356 u91 91)⟩,⟨⟨(R u76 Z790 76),(R Z5591 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1931,Z7797,Z1931,Z1931⟩,Z3337,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R (R Z5163 u20 20) u84 84) u107 107) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),Z6713,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2213 u59 59),Z3689⟩,⟨⟨(R u71 Z367 71),(R Z5320 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6885,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2482,Z3881⟩,⟨⟨Z654,(R Z5427 u91 91),Z654,Z654⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7302,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z2828,Z4624⟩,⟨⟨(R u65 Z840 65),Z5629,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,(R Z7831 u119 119),Z1971,Z1971⟩,Z3427,(R (R (R Z5068 u20 20) u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5691 u100 100) u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u71 Z2016 71),Z3521⟩,⟨⟨Z294,Z5204,Z294,Z294⟩,⟨Z1212,Z6760,Z1212,Z1212⟩,Z2323,Z3756⟩,⟨⟨(R u76 Z482 76),Z5349,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1582,Z6920,Z1582,Z1582⟩,(R (R u114 Z2612 114) u122 122),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5460 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,Z7581,Z1837,Z1837⟩,(R (R Z2928 u119 119) u128 128),(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5118 u20 20) u84 84) u107 107),Z35,Z35⟩,⟨Z1072,(R Z5754 u107 107),Z1072,Z1072⟩,Z2064,Z3589⟩,⟨⟨(R u71 Z322 71),(R Z5233 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z6812,Z1288,Z1288⟩,(R u126 Z2391 126),Z3821⟩,⟨⟨(R u76 Z583 76),Z5370,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z7026 u119 119),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2735,(R Z4245 u124 124)⟩,⟨⟨(R u71 Z748 71),Z5511,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1908,Z7712,Z1908,Z1908⟩,(R u62 Z3192 62),Z4969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5833 u124 124),Z1108,Z1108⟩,(R Z2162 u46 46),Z3653⟩,⟨⟨(R u7 Z339 7),Z5288,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1407 28),Z6864,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u127 Z2443 127),Z3861⟩,⟨⟨Z631,(R Z5395 u124 124),Z631,Z631⟩,⟨(R u114 Z1757 114),Z7195,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u62 Z2792 62),(R Z4476 u100 100)⟩,⟨⟨(R u76 Z796 76),(R Z5606 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1950 u46 46),Z7801,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3357,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5173 u20 20) u84 84) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z6718,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2244,Z3707⟩,⟨⟨Z387,(R (R Z5325 u91 91) u124 124),Z387,Z387⟩,⟨(R u62 Z1509 62),Z6889,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2491,Z4060⟩,⟨⟨(R Z675 u46 46),(R (R Z5434 u91 91) u107 107),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1821,Z7378,Z1821,Z1821⟩,(R Z2850 u63 63),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5636 u124 124),Z864,Z864⟩,⟨Z1975,Z7844,Z1975,Z1975⟩,Z3451,(R (R Z5074 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5097 u20 20) u84 84) u91 91) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5705 u100 100) u124 124),Z1023,Z1023⟩,Z2030,Z3531⟩,⟨⟨Z298,(R Z5209 u91 91),Z298,Z298⟩,⟨Z1224,Z6766,Z1224,Z1224⟩,(R (R Z2342 u105 105) u125 125),Z3763⟩,⟨⟨(R Z514 u12 12),(R (R Z5354 u100 100) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1594 127),Z6963,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2623,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5466 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1876,Z7607,Z1876,Z1876⟩,(R u57 Z2945 57),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5123 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5766 u124 124),Z1076,Z1076⟩,Z2076,Z3609⟩,⟨⟨(R u71 Z327 71),(R Z5247 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1313,Z6822,Z1313,Z1313⟩,Z2401,Z3825⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5377 u115 115),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1666 1),Z7061,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2744,Z4284⟩,⟨⟨Z762,(R Z5549 u124 124),Z762,Z762⟩,⟨Z1919,Z7723,Z1919,Z1919⟩,(R u127 (R u123 Z3256 123) 127),Z4981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5145 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5869 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2183 u105 105) u122 122),Z3665⟩,⟨⟨(R u7 Z343 7),Z5307,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1469,(R Z6868 u119 119),Z1469,Z1469⟩,Z2461,Z3868⟩,⟨⟨Z644,(R Z5401 u124 124),Z644,Z644⟩,⟨Z1773,Z7261,Z1773,Z1773⟩,(R u126 Z2807 126),Z4524⟩,⟨⟨(R u76 Z801 76),Z5613,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1955,Z7813,Z1955,Z1955⟩,Z3384,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5183 u20 20) u84 84) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z6726,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2250,Z3713⟩,⟨⟨(R u65 Z418 65),Z5332,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),Z6894,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2503 u128 128),Z4096⟩,⟨⟨Z679,(R Z5439 u91 91),Z679,Z679⟩,⟨Z1825,Z7416,Z1825,Z1825⟩,Z2885,(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨Z907,(R Z5659 u100 100),Z907,Z907⟩,(R u7 Z1984 7),Z3471,(R (R Z5078 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5084 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5670 u100 100) u124 124),Z917,Z917⟩,(R u7 Z1993 7),Z3500⟩,⟨⟨Z261,(R Z5193 u91 91),Z261,Z261⟩,⟨(R u71 Z1172 71),Z6748,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2281 76),Z3722⟩,⟨⟨Z459,Z5341,Z459,Z459⟩,⟨Z1554,Z6899,Z1554,Z1554⟩,(R u114 Z2599 114),(R (R Z4127 u20 20) u84 84)⟩,⟨⟨(R Z699 u94 94),(R (R Z5446 u91 91) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1830,Z7463,Z1830,Z1830⟩,(R Z2904 u64 64),(R (R (R Z4919 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5730 u124 124),Z1049,Z1049⟩,Z2047,Z3550⟩,⟨⟨(R u7 Z315 7),(R Z5215 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),Z6785,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2377 126),Z3800⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5360 u100 100),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u28 Z1612 28),Z6977,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2672,(R (R (R Z4172 u20 20) u84 84) u115 115)⟩,⟨⟨(R u71 Z733 71),(R (R Z5483 u91 91) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,Z7615,Z1894,Z1894⟩,(R u62 (R u57 Z2972 57) 62),Z4949⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5786 u124 124),Z1088,Z1088⟩,(R Z2082 u100 100),Z3635⟩,⟨⟨(R u71 Z332 71),Z5261,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1346 28),Z6851,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2427 u63 63),Z3833⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5386 u107 107),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1712,Z7158,Z1712,Z1712⟩,(R (R (R Z2771 u113 113) u119 119) u125 125),(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R Z783 u12 12),(R Z5582 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1924,Z7777,Z1924,Z1924⟩,Z3326,Z4988⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5155 u20 20) u84 84) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1129,Z6245,Z1129,Z1129⟩,Z2198,Z3674⟩,⟨⟨(R u71 Z364 71),(R Z5316 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6879,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3877⟩,⟨⟨Z651,(R Z5415 u124 124),Z651,Z651⟩,⟨(R (R Z1813 u100 100) u107 107),Z7278,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 (R u114 Z2816 114) 126),Z4564⟩,⟨⟨(R u1 Z814 1),(R (R Z5623 u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z7824,Z1963,Z1963⟩,Z3422,(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R Z5683 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u71 Z2007 71),Z3506⟩,⟨⟨Z269,(R Z5199 u107 107),Z269,Z269⟩,⟨(R Z1205 u20 20),Z6757,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2316 u46 46),Z3738⟩,⟨⟨(R u76 Z478 76),Z5345,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1578 u63 63),Z6909,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z5456 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1834,(R Z7473 u119 119),Z1834,Z1834⟩,Z2923,Z4924⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z5747,Z1064,Z1064⟩,Z2055,Z3583⟩,⟨⟨(R u71 Z319 71),Z5222,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z6806,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2386 126),Z3806⟩,⟨⟨(R u76 Z577 76),Z5365,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1640,Z7016,Z1640,Z1640⟩,(R (R Z2690 u20 20) u50 50),(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5503 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,Z7683,Z1900,Z1900⟩,(R u62 (R u57 Z3130 57) 62),(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R (R Z5812 u107 107) u124 124),Z1102,Z1102⟩,(R Z2157 u46 46),Z3647⟩,⟨⟨(R u7 Z336 7),Z5273,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1395 28),Z6859,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u127 Z2435 127),Z3854⟩,⟨⟨Z625,(R Z5392 u115 115),Z625,Z625⟩,⟨(R u114 Z1746 114),Z7176,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u62 Z2781 62),(R Z4360 u91 91)⟩,⟨⟨(R u76 Z791 76),(R (R Z5596 u100 100) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1937,Z7798,Z1937,Z1937⟩,Z3351,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5167 u20 20) u84 84) u115 115),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1139 7),Z6714,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2214 u59 59),Z3690⟩,⟨⟨(R u71 Z368 71),(R (R Z5322 u91 91) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6886,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2485,(R Z3914 u91 91)⟩,⟨⟨Z657,(R (R Z5431 u91 91) u100 100),Z657,Z657⟩,⟨(R (R Z1817 u107 107) u115 115),Z7337,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2829,Z4636⟩,⟨⟨(R u65 Z843 65),(R Z5630 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,Z7834,Z1972,Z1972⟩,Z3428,(R (R Z5070 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5698 u100 100) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,(R u71 Z2018 71),Z3525⟩,⟨⟨Z295,Z5205,Z295,Z295⟩,⟨Z1217,Z6761,Z1217,Z1217⟩,Z2325,Z3759⟩,⟨⟨Z485,(R Z5350 u124 124),Z485,Z485⟩,⟨(R u127 Z1583 127),Z6925,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2617,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5461 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,Z7598,Z1838,Z1838⟩,(R (R Z2929 u119 119) u128 128),(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5119 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R Z5757 u107 107),Z1073,Z1073⟩,Z2070,Z3594⟩,⟨⟨(R u71 Z324 71),Z5236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1291 28),Z6813,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u126 Z2393 126),Z3822⟩,⟨⟨(R u76 Z585 76),(R Z5371 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7030 u119 119),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2740,(R Z4256 u91 91)⟩,⟨⟨(R u71 Z749 71),Z5513,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1909,Z7714,Z1909,Z1909⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5141 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5845 u115 115) u124 124),Z1114,Z1114⟩,Z2173,Z3656⟩,⟨⟨(R u7 Z340 7),(R Z5290 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z6865,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,(R Z2449 u107 107),Z3862⟩,⟨⟨Z632,(R Z5398 u115 115),Z632,Z632⟩,⟨(R u114 Z1758 114),Z7223,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 Z2800 126),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u76 Z797 76),(R Z5608 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1951,(R Z7802 u119 119),Z1951,Z1951⟩,Z3359,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5174 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z6723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2245,Z3708⟩,⟨⟨(R u1 Z389 1),(R Z5328 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1510 62),Z6890,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2495,(R Z4064 u91 91)⟩,⟨⟨(R Z676 u46 46),(R Z5435 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1822,Z7393,Z1822,Z1822⟩,(R Z2851 u63 63),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5645 u115 115) u124 124),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1976,(R Z7845 u119 119),Z1976,Z1976⟩,Z3456,(R (R Z5075 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5713,Z1028,Z1028⟩,Z2038,Z3534⟩,⟨⟨(R u7 Z304 7),(R (R Z5210 u91 91) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1228,Z6767,Z1228,Z1228⟩,(R (R Z2344 u105 105) u125 125),Z3784⟩,⟨⟨(R Z515 u12 12),(R Z5355 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1595 127),Z6966,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2632,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5468 u91 91) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,Z7608,Z1879,Z1879⟩,(R u57 Z2946 57),Z4941⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5124 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5770,Z1077,Z1077⟩,(R Z2077 u100 100),Z3610⟩,⟨⟨(R u71 Z328 71),(R Z5254 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z6828 u119 119),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,Z2402,Z3826⟩,⟨⟨(R u76 Z594 76),Z5378,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1672 1),Z7075,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2766 u113 113) u119 119) u125 125),Z4288⟩,⟨⟨Z773,(R (R Z5557 u107 107) u124 124),Z773,Z773⟩,⟨Z1920,Z7728,Z1920,Z1920⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5146 u20 20) u84 84) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),Z6029,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2185 u105 105) u122 122),Z3666⟩,⟨⟨(R u7 Z344 7),(R Z5308 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1470,Z6869,Z1470,Z1470⟩,Z2463,Z3873⟩,⟨⟨Z646,(R Z5409 u115 115),Z646,Z646⟩,⟨Z1787,Z7265,Z1787,Z1787⟩,(R u126 (R u114 Z2809 114) 126),Z4528⟩,⟨⟨(R u76 Z803 76),Z5614,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1957,Z7818,Z1957,Z1957⟩,Z3385,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5184 u20 20) u84 84) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6730 u119 119),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2253,Z3715⟩,⟨⟨(R u65 Z424 65),(R Z5335 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1518 62),Z6895,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2504 u128 128),Z4108⟩,⟨⟨Z682,(R Z5440 u91 91),Z682,Z682⟩,⟨Z1826,Z7418,Z1826,Z1826⟩,Z2888,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u114 Z908 114),(R (R Z5661 u100 100) u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u7 Z1986 7),Z3472,(R (R (R Z5079 u20 20) u84 84) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21096 ok21096)
