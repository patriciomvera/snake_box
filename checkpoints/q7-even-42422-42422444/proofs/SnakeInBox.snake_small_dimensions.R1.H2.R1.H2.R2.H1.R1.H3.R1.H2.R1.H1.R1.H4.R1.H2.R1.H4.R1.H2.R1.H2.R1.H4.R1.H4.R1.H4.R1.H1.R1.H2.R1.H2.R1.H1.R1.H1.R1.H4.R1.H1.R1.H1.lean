import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33684 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 131956697071716) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1144019321196298398) (lf 8781559997477323096102) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 6913024035)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 7231916385199915925512) (lf 26940786663461) (lf 26940786663461)) (lf 120410416455883) (lf 8523735119)) (node (node (lf 7822230220957885309074) (lf 117659019165736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449485359) (lf 765688909446594572) (lf 7449485359) (lf 7449485359)) (lf 1008921229322190992) (lf 16577781943)) (node (node (lf 981886983952629915) (lf 8412670162993851039802) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309015) (lf 7305793441184017317910) (lf 4228309015) (lf 4228309015)) (lf 50033349713947) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902627) (lf 1071961172771455038) (lf 29139809902627) (lf 29139809902627)) (node (lf 5704884293) (lf 7674728336952530599984) (lf 5704884293) (lf 5704884293)) (lf 15369781444)) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (node (lf 7046832169) (lf 7674737322161552801800) (lf 7046832169) (lf 7046832169)) (lf 1495239061920055308) (lf 1144045712428351662)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 1071933684510949388) (lf 16040583343) (lf 16040583343)) (lf 14430134467) (lf 140204243140798)) (node (node (lf 720662262378037388) (lf 1736788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107986125593821334) (lf 891797395594592282) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690001999) (lf 3522869))) (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (node (lf 125905692598437) (lf 7305577260705321746440) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839556) (lf 8191291221909447508030) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 127008828350631)) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 3959791659) (lf 7010429357724455305228) (lf 3959791659) (lf 3959791659)) (lf 6375989323) (lf 16174940336)) (node (node (lf 18143619751945) (lf 112162266251316) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 7010483405318030360596) (lf 797232803100295312) (lf 797232803100295312)) (lf 1761367) (lf 3244301)) (node (node (lf 10671579287) (lf 117661435084876) (lf 10671579287) (lf 10671579287)) (node (lf 1414162721943142426) (lf 936836690403262496) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109426215) (lf 6272631650169745866760) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436399685) (lf 8781560015069509140550) (lf 5436399685) (lf 5436399685)) (lf 7047274537)) (node (node (lf 83418980732527781374738436) (lf 94569274638376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1351106279510458380) (lf 6125012663782550487052) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6510223439) (lf 1728691)) (node (node (lf 32437539397651) (lf 112162400469046) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388627) (lf 720658410730946582) (lf 12282388627) (lf 12282388627)) (lf 118211661586583) (lf 3293467)) (node (node (lf 10625756950164884652056) (lf 123159664394326) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 8191246171619522560036) (lf 1564735) (lf 1564735)) (lf 9371950412022486253726) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 792726999885283370) (lf 4765294659) (lf 4765294659)) (lf 15504007363)) (node (node (lf 1695903) (lf 8412670144302153367576) (lf 1695903) (lf 1695903)) (node (lf 3288670247) (lf 8781442887394336833544) (lf 3288670247) (lf 3288670247)) (lf 113263389532354) (lf 140203907735783)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 7231979437793722482700) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 2089087)) (node (node (lf 18143888236565) (lf 123157785346106) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 7674755344256643710998) (lf 34638307581975) (lf 34638307581975)) (lf 1558295504352788506) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 6051162634893771505672) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 8781587024572645507120) (lf 117111747289283) (lf 117111747289283)) (lf 1892455)) (node (node (lf 14026940557) (lf 98966515908636) (lf 14026940557) (lf 14026940557)) (node (lf 92919941079177) (lf 909801898499457032) (lf 92919941079177) (lf 92919941079177)) (lf 114912724033677) (lf 62129856716849)) (node (node (lf 819742003801809042) (lf 125355869110316) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62125695672361) (lf 7305586274501646270484) (lf 62125695672361) (lf 62125695672361)) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 4228128799) (lf 1785946) (lf 4228128799) (lf 4228128799)) (node (lf 3691421721) (lf 7674638256163890004000) (lf 3691421721) (lf 3691421721)) (lf 52232909938719) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229502117) (lf 7010438362724686807048) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 1071961172301643838) (lf 6912925767) (lf 6912925767)) (lf 135805189808295)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 7674512144379207122956) (lf 102816082649251) (lf 102816082649251)) (lf 7449862223) (lf 974947)) (node (node (lf 84122774184073) (lf 119858847760436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026295952) (lf 7674566191972782178324) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12618104419007622332438) (lf 3260687)) (node (node (lf 14966579351) (lf 126457528238156) (lf 14966579351) (lf 14966579351)) (node (lf 12550824091) (lf 7010510435711887654948) (lf 12550824091) (lf 12550824091)) (lf 122610245099727) (lf 3408201))) (node (node (node (lf 774704907479523460) (lf 92369177608216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127004935774371) (lf 8781388844198808289288) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436399625) (lf 8781650087062056714310) (lf 5436399625) (lf 5436399625)) (lf 7584161833)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 6051252709085342334988) (lf 11879686315) (lf 11879686315)) (lf 62128917192781) (lf 958517)) (node (node (lf 10404369013426501148690) (lf 117659958689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1482805) (lf 7010501420816051503126) (lf 1482805) (lf 1482805)) (lf 15101255893) (lf 3522845)) (node (node (lf 88521357631641) (lf 139652339056726) (lf 88521357631641) (lf 88521357631641)) (node (lf 11732412989545260630046) (lf 765703203097755686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 193520556818464) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 76973666533388) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 7305793452179133595690) (lf 14161584323) (lf 14161584323)) (lf 57731139264581)) (node (node (lf 1140957193) (lf 119856968712216) (lf 1140957193) (lf 1140957193)) (node (lf 7046766631) (lf 8191210127429340741640) (lf 7046766631) (lf 7046766631)) (lf 1679437) (lf 140203907735727)) (node (node (lf 10256777044238889312274) (lf 98967589650476) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11879702695) (lf 7305793435686459179020) (lf 11879702695) (lf 11879702695)) (lf 5704933395) (lf 1720444884563509310)) (node (node (lf 1279039888305635348) (lf 139650460008506) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 100617327796375) (lf 7010483408616565243930) (lf 100617327796375) (lf 100617327796375)) (lf 122060489244874) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 7305541231908302716936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 7674728344649111994430) (lf 117111747289221) (lf 117111747289221)) (lf 61029808136231)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (node (lf 96768366002340) (lf 1071931485487693832) (lf 96768366002340) (lf 96768366002340)) (lf 112713499443340) (lf 1657386792661942320)) (node (node (lf 963870386419851410) (lf 100067638165556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11216124826914660876304) (lf 6125012668180596998164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1531287650685304852) (lf 3383707)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (node (lf 171527438237720) (lf 7674701306558673305632) (lf 171527438237720) (lf 171527438237720)) (lf 105785658228184424664121374) (lf 3506491))) (node (node (node (lf 92369178402948) (lf 3359103) (lf 92369178402948) (lf 92369178402948)) (node (lf 8412490009117514285188) (lf 675614717875765256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 891820485338775620) (lf 127007486173379) (lf 127007486173379)) (lf 1108012517094375590)) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266125508770) (lf 6051207673089068548108) (lf 102266125508770) (lf 102266125508770)) (lf 16040730831) (lf 811059)) (node (node (lf 10268893321) (lf 131953475846196) (lf 10268893321) (lf 10268893321)) (node (lf 3959857203) (lf 7674701299961603538964) (lf 3959857203) (lf 3959857203)) (lf 14430134423) (lf 3162391)) (node (node (lf 53328528793629) (lf 119860995244116) (lf 53328528793629) (lf 53328528793629)) (node (lf 855786745484361882) (lf 7231889378995314442276) (lf 855786745484361882) (lf 855786745484361882)) (lf 140202699612319) (lf 3490125))) (node (node (node (lf 918828892453707908) (lf 100065759117336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875298467) (lf 7305658325498614562824) (lf 127005875298467) (lf 127005875298467)) (node (lf 7046995977) (lf 1071971067906293840) (lf 7046995977) (lf 7046995977)) (lf 199018987405354)) (node (node (lf 99516071190661) (lf 119858042454056) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390243469) (lf 7305631306099873546252) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573325) (lf 8523800631)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363716796102272647188) (lf 6494019608349008805910) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15034138836) (lf 3277089)) (node (node (lf 123705863938201) (lf 9371981937213971415130) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309471) (lf 855775195645329446) (lf 105015911309471) (lf 105015911309471)) (lf 123710025113761) (lf 3490139)))) (node (node (node (node (lf 106663500726404) (lf 3391851) (lf 106663500726404) (lf 106663500726404)) (node (lf 12013887651) (lf 1071950177655177258) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8781541985277836836906) (lf 15235342531) (lf 15235342531)) (lf 13134604255219359170596)) (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (node (lf 2751766537) (lf 7453367386077380771848) (lf 2751766537) (lf 2751766537)) (lf 44535388872717) (lf 1144046262788341934)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 7453376395475658784780) (lf 12819226795) (lf 12819226795)) (lf 14698586323) (lf 140204310257855)) (node (node (lf 10537361557) (lf 139651667968076) (lf 10537361557) (lf 10537361557)) (node (lf 135801968320663) (lf 8191093043734633545754) (lf 135801968320663) (lf 135801968320663)) (lf 999919527894007962) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130211) (lf 5682263782215928414216) (lf 125905424130211) (lf 125905424130211)) (node (lf 954875284410613892) (lf 8191246185913173721150) (lf 954875284410613892) (lf 954875284410613892)) (lf 108203214782563847118569510)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 96768365985928) (lf 6051198665889813790732) (lf 96768365985928) (lf 96768365985928)) (lf 5436465223) (lf 16175186128)) (node (node (lf 1677910037) (lf 123157382692916) (lf 1677910037) (lf 1677910037)) (node (lf 97318390276241) (lf 7674539170375017906196) (lf 97318390276241) (lf 97318390276241)) (lf 14295916693) (lf 3260681)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 882793494874718240) (lf 1531963) (lf 1531963)) (lf 123710025195727) (lf 3277119))) (node (node (node (lf 9887652997286160605188) (lf 3473791) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 56628540153895) (lf 7305631303900850290696) (lf 56628540153895) (lf 56628540153895)) (node (lf 126457663250626) (lf 999906876395864132) (lf 126457663250626) (lf 126457663250626)) (lf 7047274597)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055131661) (lf 7453160222693544607756) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 2023635)) (node (node (lf 10805780617) (lf 117659958689846) (lf 10805780617) (lf 10805780617)) (node (lf 12148170915) (lf 999880488116797460) (lf 12148170915) (lf 12148170915)) (lf 16577650887) (lf 3293463)) (node (node (lf 53328528777233) (lf 131955623329876) (lf 53328528777233) (lf 53328528777233)) (node (lf 1482925) (lf 792723701350400036) (lf 1482925) (lf 1482925)) (lf 8265145767599913156766) (lf 3473749))) (node (node (node (lf 385055) (lf 117657945423896) (lf 385055) (lf 385055)) (node (lf 1035927981128999074) (lf 8781397851398063046664) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1663051) (lf 7584211047)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 738667311682322444) (lf 1433647) (lf 1433647)) (lf 123709085556881) (lf 17114783975)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 7305766419586253045782) (lf 12148056213) (lf 12148056213)) (lf 15034138776) (lf 3162407)) (node (node (lf 8264866511433774596240) (lf 126458870415456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 140200551833775) (lf 7453376409769309945894) (lf 140200551833775) (lf 140200551833775)) (lf 6913040483) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 999890383721447462) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15504023779)) (node (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 2751782949) (lf 7305703361494888349704) (lf 2751782949) (lf 2751782949)) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 7822230218758660702340) (lf 8486484150990983086120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3154468903) (lf 7305703363693911605260) (lf 3154468903) (lf 3154468903)) (lf 1080978823360118928) (lf 16577650871)) (node (node (lf 981886983818403986) (lf 116560715481146) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3691307031) (lf 7453367393773962166294) (lf 3691307031) (lf 3691307031)) (lf 1558297154224275530) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338083) (lf 5460866824533992112136) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778626117) (lf 882802290967740464) (lf 6778626117) (lf 6778626117)) (lf 15369781412)) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (node (lf 57727649128457) (lf 8191246156226359771144) (lf 57727649128457) (lf 57727649128457)) (lf 114912724082885) (lf 1974385)) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 5903633724897170210836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430134419) (lf 140203706269886)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 1107989974220062870) (lf 747685506053357600) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 69825498701911) (lf 3227961))) (node (node (node (lf 9740061028098951421956) (lf 3375485) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 99517145063557) (lf 7674512142180183867400) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 936853183077679166) (lf 1630279) (lf 1630279)) (lf 135805726941383)) (node (node (lf 12013707411) (lf 8265096193911231774748) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 7231790286609372577804) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7449731147) (lf 974965)) (node (node (lf 2214797333) (lf 8412670159695316156468) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328744) (lf 7231844334202947633172) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 52232641372183) (lf 3162383)) (node (node (lf 12819095707) (lf 119860458373196) (lf 12819095707) (lf 12819095707)) (node (lf 12819325099) (lf 999887085186564128) (lf 12819325099) (lf 12819325099)) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 112711552868493) (lf 6346436649659320827928) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109418018) (lf 6493992579054663139336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047012421) (lf 8191291226307494019142) (lf 7047012421) (lf 7047012421)) (lf 7584161893)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (node (lf 1351104630041640972) (lf 7010456379322219577356) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 7583965263) (lf 135255098540210)) (node (node (lf 50031738724379) (lf 7896161326730020814902) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 6125057705276382412822) (lf 12550824099) (lf 12550824099)) (lf 135804653068487) (lf 3375389)) (node (node (lf 10625756950164884652048) (lf 125358687682646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638576148527) (lf 8191291207615796346916) (lf 34638576148527) (lf 34638576148527)) (lf 1843297) (lf 3424599)))) (node (node (node (node (lf 1161964990027153412) (lf 3539301) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11208532131) (lf 666609718516678668) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 7231979454286396899370) (lf 5033746499) (lf 5033746499)) (lf 15504007331)) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (node (lf 26940786663433) (lf 7231979435594699227144) (lf 26940786663433) (lf 26940786663433)) (lf 119860593524939) (lf 132507192058063)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 7674701295563557027852) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 69826438225983)) (node (node (lf 18143888236557) (lf 125356808634426) (lf 18143888236557) (lf 18143888236557)) (node (lf 65425170161703) (lf 936831192845123606) (lf 65425170161703) (lf 65425170161703)) (lf 122610245066955) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 6272523563778688778248) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311491) (lf 1071953475720249392) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616135)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (node (lf 97318121824393) (lf 8191291192222633558024) (lf 97318121824393) (lf 97318121824393)) (lf 114362968260804) (lf 62129454063665)) (node (node (lf 963857191877664914) (lf 126455380754476) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11215841098488869093392) (lf 7674521155976508391444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1744981) (lf 3252619)) (node (node (lf 6375612447) (lf 139652607492186) (lf 6375612447) (lf 6375612447)) (node (lf 3691323417) (lf 792721502327144480) (lf 3691323417) (lf 3691323417)) (lf 69825364418591) (lf 3391803))) (node (node (node (lf 756688309946753156) (lf 3473789) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 125905692565637) (lf 7231799291609604079624) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 7453376426261984362564) (lf 56630687883331) (lf 56630687883331)) (lf 1108016365720846534)) (node (node (lf 14161207443) (lf 8486484144393913319452) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 8191020978444014092300) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027448523) (lf 974931)) (node (node (lf 10268893333) (lf 123157382692916) (lf 10268893333) (lf 10268893333)) (node (lf 1080961228892078224) (lf 720657311219318804) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12618104422856248573974) (lf 3293455)) (node (node (lf 14966841503) (lf 131955086458956) (lf 14966841503) (lf 14966841503)) (node (lf 12550758555) (lf 7305658340891777351716) (lf 12550758555) (lf 12550758555)) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 918820095555379332) (lf 94568200896536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 100617059377319) (lf 6272640657369000624136) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012361) (lf 1071965570348154950) (lf 7047012361) (lf 7047012361)) (lf 7449894987)) (node (node (lf 117110136283283) (lf 102265856147496) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390292621) (lf 6125039685380314759180) (lf 97318390292621) (lf 97318390292621)) (lf 7584096337) (lf 2023543)) (node (node (lf 87421711769747) (lf 119858981978166) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187621) (lf 8191093041535610290198) (lf 3557187621) (lf 3557187621)) (lf 14430150809) (lf 3178785)) (node (node (lf 123705863954589) (lf 123159932829786) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732696719070564040734) (lf 792724800862027814) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 193520556703776) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 855771897982861344) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 882798992432857130) (lf 15235326147) (lf 15235326147)) (lf 55531981545509)) (node (node (lf 2214731789) (lf 8855446045267516456984) (lf 2214731789) (lf 2214731789)) (node (lf 57727112241161) (lf 855758702970912776) (lf 57727112241161) (lf 57727112241161)) (lf 44535388921925) (lf 140203773452495)) (node (node (lf 10256777044239291973655) (lf 100067101294636) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819243183) (lf 7453367388276404027404) (lf 12819243183) (lf 12819243183)) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 1279038238836817932) (lf 125358016593996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642742935) (lf 7231844337501482516506) (lf 105015642742935) (lf 105015642742935)) (lf 122060489244826) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 7453115184498247565320) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311429) (lf 882809987549134910) (lf 125907840311429) (lf 125907840311429)) (lf 108203214782563847118798918)) (node (node (lf 14027071633) (lf 112160655638556) (lf 14027071633) (lf 14027071633)) (node (lf 792726454291169416) (lf 5534689831825006821388) (lf 792726454291169416) (lf 792726454291169416)) (lf 114362968211596) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 7010456383720266088468) (lf 97318524526761) (lf 97318524526761)) (lf 12544308434414017740820) (lf 3178761)) (node (node (lf 4228112407) (lf 1867876) (lf 4228112407) (lf 4228112407)) (node (lf 1405152774043533336) (lf 8191210140623480274976) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 105785658228184424395685918) (lf 3522875))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 92369178460297) (lf 92369178460297)) (node (lf 8412526037914533249156) (lf 5903651732698609958920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 909834883848290372) (lf 127008023044291) (lf 127008023044291)) (lf 1108016365720617126)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 102266259726498) (lf 6272568601973985820684) (lf 102266259726498) (lf 102266259726498)) (lf 13893198023) (lf 679987)) (node (node (lf 88520954912905) (lf 139650057355316) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 8191210134026410508308) (lf 3959873587) (lf 3959873587)) (lf 14967038151) (lf 3211543)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (node (lf 1532085) (lf 7305676355290286866468) (lf 1532085) (lf 1532085)) (lf 140202699579599) (lf 3375445))) (node (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (node (lf 127005875364007) (lf 7453232278088559411208) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094281) (lf 1071978764487688286) (lf 7047094281) (lf 7047094281)) (lf 199018987208746)) (node (node (lf 117108257235077) (lf 123156577386536) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686285) (lf 7453205258689818394636) (lf 11879686285) (lf 11879686285)) (lf 132505178595533) (lf 7986798679)) (node (node (lf 120409073885339) (lf 131953610063926) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170917) (lf 7305703369191469744150) (lf 12148170917) (lf 12148170917)) (lf 123159665344664) (lf 3293473)) (node (node (lf 123705863938193) (lf 131956025983066) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 7305793449980110340134) (lf 140200551866551) (lf 140200551866551)) (lf 15101206689) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 936845487368699952) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 7674755355251759988778) (lf 14161633475) (lf 14161633475)) (lf 13134604253569890156580)) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (node (lf 7046766629) (lf 7674728314962298044424) (lf 7046766629) (lf 7046766629)) (lf 1495239061920104516) (lf 1080995317645164718)) (node (node (lf 118207768879251) (lf 1409068) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 891789699013197836) (lf 16040452267) (lf 16040452267)) (lf 14295916739) (lf 140203773386943)) (node (node (lf 10537361549) (lf 117661971955796) (lf 10537361549) (lf 10537361549)) (node (lf 855784546461073558) (lf 6494019610548032061466) (lf 855784546461073558) (lf 855784546461073558)) (lf 1826911) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 5903624711100845686792) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 891817186803892286) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108203214782563297027211302)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 6376005711) (lf 16175186096)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 693635713455046676) (lf 132503030833321) (lf 132503030833321)) (lf 117112149942421) (lf 3293449)) (node (node (lf 10805829783) (lf 1966192) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 891800694129475616) (lf 34638576050203) (lf 34638576050203)) (lf 140202833862875) (lf 3309887))) (node (node (node (lf 9887797112474236461060) (lf 3506559) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10846928735012546469922) (lf 7674566185375712411656) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 126458200121538) (lf 8781650085962545086532) (lf 126458200121538) (lf 126458200121538)) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 94569274638376) (lf 46732801155093) (lf 46732801155093)) (node (lf 24741897609229) (lf 7674521151578461880332) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 2023603)) (node (node (lf 720660063086346376) (lf 125356540198966) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170899) (lf 1071938082557460500) (lf 12148170899) (lf 12148170899)) (lf 14430036119) (lf 3326231)) (node (node (lf 53328528744465) (lf 139652204838996) (lf 53328528744465) (lf 53328528744465)) (node (lf 1482909) (lf 8781442902787499622436) (lf 1482909) (lf 1482909)) (lf 9371954918371161194654) (lf 3490133))) (node (node (node (lf 647199) (lf 125354526933016) (lf 647199) (lf 647199)) (node (lf 1035927981531660455) (lf 6494019600652427411464) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5302231115) (lf 8523751535)) (node (node (lf 117110136283269) (lf 1376296) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719403) (lf 7231871351402665394188) (lf 3288719403) (lf 3288719403)) (lf 132505178579089) (lf 17114783959)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517749035156) (lf 7453340372176197894166) (lf 99517749035156) (lf 99517749035156)) (lf 15034122392) (lf 3211559)) (node (node (lf 1008894837821505688) (lf 131956428636256) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140200551833759) (lf 7674737338654227218470) (lf 140200551833759) (lf 140200551833759)) (lf 827491) (lf 3408225))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (node (lf 1144019320927797406) (lf 8781650069469870669862) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15369789635)) (node (node (lf 1695889) (lf 8855355973274968883224) (lf 1695889) (lf 1695889)) (node (lf 22542605918217) (lf 7674638242969750470664) (lf 22542605918217) (lf 22542605918217)) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 7822230220957683957892) (lf 119858042454056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 7674638245168773726220) (lf 4228243499) (lf 4228243499)) (lf 1080987069898670224) (lf 1144050110474928310)) (node (node (lf 981886983952621714) (lf 117660227125306) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307680295) (lf 7674728322658879438870) (lf 34638307680295) (lf 34638307680295)) (lf 1558297154224275482) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 5682227753418909384712) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778691653) (lf 7674737344151785357360) (lf 6778691653) (lf 6778691653)) (lf 125909249589412)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 7046766601) (lf 891787499989942280) (lf 7046766601) (lf 7046766601)) (lf 114912724082829) (lf 62129856913489)) (node (node (lf 118209782145171) (lf 119858310889516) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 7010438369321756573716) (lf 1450033) (lf 1450033)) (lf 14698569923) (lf 1148553160883421374)) (node (node (lf 2214846491) (lf 1753174) (lf 2214846491) (lf 2214846491)) (node (lf 9076653868811560468630) (lf 7231916398394055458848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690001951) (lf 3277113))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229469349) (lf 666607518621007880) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839118407) (lf 8781587032269226901566) (lf 5839118407) (lf 5839118407)) (lf 135805726941351)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 96218878664867) (lf 7305577262904345001996) (lf 96218878664867) (lf 96218878664867)) (lf 6375989319) (lf 958563)) (node (node (lf 1677893641) (lf 116560312827956) (lf 1677893641) (lf 1677893641)) (node (lf 8855234388183685070992) (lf 7305631310497920057364) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12618104422856248672326) (lf 3211535)) (node (node (lf 14966579355) (lf 123158993305676) (lf 14966579355) (lf 14966579355)) (node (lf 12819325083) (lf 1071944679627227168) (lf 12819325083) (lf 12819325083)) (lf 140202833862863) (lf 3260743))) (node (node (node (lf 112710479093893) (lf 6862945483724127797272) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218610196643) (lf 7305649318299359805448) (lf 96218610196643) (lf 96218610196643)) (node (lf 4765294601) (lf 936857581124190278) (lf 4765294601) (lf 4765294601)) (lf 62129454227497)) (node (node (lf 99516071190675) (lf 7822239234749645635624) (lf 99516071190675) (lf 99516071190675)) (node (lf 1351106279510409228) (lf 7231817308207136849932) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6510223437) (lf 958565)) (node (node (lf 50031738740763) (lf 8486457137089800208438) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 6272631657866327261206) (lf 12550824083) (lf 12550824083)) (lf 122609976533143) (lf 3440925)) (node (node (lf 10625756950164884619280) (lf 126458199326806) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705591) (lf 999889284209819684) (lf 69823216705591) (lf 69823216705591)) (lf 53332689952801) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 720652914045222924) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 7674701312056231444522) (lf 13356277955) (lf 13356277955)) (lf 1035953273856082082)) (node (node (lf 113261375897744) (lf 117657945423896) (lf 113261375897744) (lf 113261375897744)) (node (lf 57727649128487) (lf 7305766411889671651336) (lf 57727649128487) (lf 57727649128487)) (lf 119860459299010) (lf 132507192058031)) (node (node (lf 10256632915856673923090) (lf 131952670539816) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449600047) (lf 8191210129628363997196) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 1720444884563640414)) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 6051252716781923729434) (lf 105015642841255) (lf 105015642841255)) (lf 122610245066907) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 6493884492663606050824) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 7305793463174249873470) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616103)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 97318121808009) (lf 936823496263729160) (lf 97318121808009) (lf 97318121808009)) (lf 936861435992506508) (lf 1657386792662138960)) (node (node (lf 963870386017198226) (lf 131952938975276) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 91882494582086001678942224) (lf 675621314945531924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 46734814781461) (lf 3318163)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (node (lf 3557105689) (lf 7231979448788838760480) (lf 3557105689) (lf 3557105689)) (lf 105784551419033653416149022) (lf 3440955))) (node (node (node (lf 83572548509828) (lf 3506557) (lf 83572548509828) (lf 83572548509828)) (node (lf 125906229436549) (lf 7305586267904576503816) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 7674737355146901635140) (lf 56630687948871) (lf 56630687948871)) (lf 1108016365720846502)) (node (node (lf 12013756563) (lf 119857237147676) (lf 12013756563) (lf 12013756563)) (node (lf 95669055742114) (lf 666609717644263436) (lf 95669055742114) (lf 95669055742114)) (lf 14027448519) (lf 974899)) (node (node (lf 88520954929289) (lf 125356405981236) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 7305703368091958116372) (lf 1466419) (lf 1466419)) (lf 14967038163) (lf 3326223)) (node (node (lf 8191210140627843104918) (lf 139651667968076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 8191102056431446442020) (lf 105015911276699) (lf 105015911276699)) (lf 122610245099679) (lf 3490121))) (node (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127005338443943) (lf 6494001586253917896712) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094341) (lf 1071967769371410506) (lf 7047094341) (lf 7047094341)) (lf 7449698347)) (node (node (lf 99516339658901) (lf 112161460944936) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 7010483400919983849484) (lf 11611234469) (lf 11611234469)) (lf 6510223377) (lf 8523800679)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187605) (lf 7453232285785140805654) (lf 3557187605) (lf 3557187605)) (lf 15101255833) (lf 3211553)) (node (node (lf 123705863954585) (lf 125358956118106) (lf 123705863954585) (lf 123705863954585)) (node (lf 96114251522628260181950494) (lf 7231979452087373643814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15101321425) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 87968782811168) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 7453376411968333201450) (lf 13624729795) (lf 13624729795)) (lf 57731139018789)) (node (node (lf 3288473613) (lf 125354526933016) (lf 3288473613) (lf 3288473613)) (node (lf 26940786647049) (lf 8781505937789120135176) (lf 26940786647049) (lf 26940786647049)) (lf 44535388921869) (lf 140203773452463)) (node (node (lf 10256777044239291965458) (lf 102266124582956) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040468655) (lf 882782499758440460) (lf 16040468655) (lf 16040468655)) (lf 5839151123) (lf 140204310388959)) (node (node (lf 1279039888305586188) (lf 131955086458956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135802505322663) (lf 7305631313796454940698) (lf 135802505322663) (lf 135802505322663)) (lf 122060489179290) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552483) (lf 7674476113383164837896) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377182341) (lf 8781532989073698357310) (lf 125908377182341) (lf 125908377182341)) (lf 108203214782563847118798886)) (node (node (lf 14027202705) (lf 117658213859356) (lf 14027202705) (lf 14027202705)) (node (lf 92919873962120) (lf 5682263784414951669772) (lf 92919873962120) (lf 92919873962120)) (lf 1695823) (lf 1657386792259289136)) (node (node (lf 18143619768341) (lf 102266661453876) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 7231817312605183361044) (lf 132503030849709) (lf 132503030849709)) (lf 1531287650685190164) (lf 3211529)) (node (node (lf 6375596055) (lf 139653278580836) (lf 6375596055) (lf 6375596055)) (node (lf 171527438139416) (lf 855771897110446112) (lf 171527438139416) (lf 171527438139416)) (lf 105785658223678075989245982) (lf 3162431))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 7010483398720960593928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 8191291225207982391364) (lf 127008023109831) (lf 127008023109831)) (lf 9076870067985174806694)) (node (node (lf 46732801122323) (lf 126454307012636) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 6493929530858903093260) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 13651122103079349665842)) (node (node (lf 10805780629) (lf 102266795671606) (lf 10805780629) (lf 10805780629)) (node (lf 12282405043) (lf 882786897804951572) (lf 12282405043) (lf 12282405043)) (lf 16577716439) (lf 3227927)) (node (node (lf 18143888220177) (lf 125358553464916) (lf 18143888220177) (lf 18143888220177)) (node (lf 1532077) (lf 765702103586127908) (lf 1532077) (lf 1532077)) (lf 140202699579551) (lf 3391829))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (node (lf 819750800968704162) (lf 7674593206973476683784) (lf 819750800968704162) (lf 819750800968704162)) (lf 1477237857751449668) (lf 199018181902378)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611185293) (lf 720652913172807692) (lf 11611185293) (lf 11611185293)) (lf 132506252353743) (lf 7986798647)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170901) (lf 7674638250666331865110) (lf 12148170901) (lf 12148170901)) (lf 123159665344664) (lf 3326241)) (node (node (lf 123705863905425) (lf 139652607492186) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866543) (lf 7674728331454972461094) (lf 140200551866543) (lf 140200551866543)) (lf 123709957996704) (lf 3277151)))) (node (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 96764875833392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 1071950177185366058) (lf 15235375299) (lf 15235375299)) (lf 13134604255219358924836)) (node (node (lf 3288604689) (lf 6346436651858344083484) (lf 3288604689) (lf 3288604689)) (node (lf 57727112224777) (lf 882780300735184904) (lf 57727112224777) (lf 57727112224777)) (lf 1495239061920104460) (lf 1144046262788145326)) (node (node (lf 100615985504407) (lf 112161729380396) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 8781559983183671934988) (lf 12819226791) (lf 12819226791)) (lf 14295916691) (lf 140204243271902)) (node (node (lf 10805813389) (lf 123159530176596) (lf 10805813389) (lf 10805813389)) (node (lf 1107989974220161190) (lf 7231979445490303877146) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690034775) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436579) (lf 7010429355525432049672) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 8781541996272953114686) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407143526599)) (node (node (lf 1812127763) (lf 1277980) (lf 1812127763) (lf 1812127763)) (node (lf 3154485291) (lf 6272559594774731063308) (lf 3154485291) (lf 3154485291)) (lf 7449747535) (lf 132507124760752)) (node (node (lf 2214797335) (lf 126455917625396) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833297) (lf 6051252713483388846100) (lf 132503030833297) (lf 132503030833297)) (lf 14295802005) (lf 3178765)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629418) (lf 8781541979780278698016) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10847144907794660253730) (lf 720650714149552136) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 126458200178887) (lf 1071964470836527172) (lf 126458200178887) (lf 126458200178887)) (lf 7584161895)) (node (node (lf 46732801187861) (lf 7822194198753371848744) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055082509) (lf 675616916899020812) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 1859795)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 6272586621870053474326) (lf 12550856883) (lf 12550856883)) (lf 16577650839) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 119861129461846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1417373) (lf 7231979450987862016036) (lf 1417373) (lf 1417373)) (lf 9371954918371161129118) (lf 3539285))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (node (lf 1035927981531652258) (lf 7231889363602151653384) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6107537483) (lf 69826572574823)) (node (node (lf 6641530511650192507012) (lf 112161460944936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 747674510937079820) (lf 3288719399) (lf 3288719399)) (lf 132506252353681) (lf 17114783927)) (node (node (lf 837756402579759250) (lf 1523770) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 7674701301061115166742) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3227943)) (node (node (lf 1008894837821505680) (lf 139653010145376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 860289795624386718) (lf 8191246172719034187814) (lf 860289795624386718) (lf 860289795624386718)) (lf 843875) (lf 3490145))))) (node (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (node (lf 9371806279240076607646) (lf 1071947978162110502) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15369789603)) (node (node (lf 1433759) (lf 112160387203096) (lf 1433759) (lf 1433759)) (node (lf 57727112241189) (lf 792708308187611144) (lf 57727112241189) (lf 57727112241189)) (lf 981897982156300482) (lf 110621361578709332299202606)) (node (node (lf 7822230220957885309060) (lf 123156577386536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 792710507210866700) (lf 7449468971) (lf 7449468971)) (lf 1080987069898653840) (lf 3113076)) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (node (lf 30239992635415) (lf 7674737329858134196246) (lf 30239992635415) (lf 30239992635415)) (lf 1558297154224209946) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 5903588682303826657288) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 8781541988576371720240) (lf 55531042086981) (lf 55531042086981)) (lf 15369535652)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 97318121824421) (lf 7674755336560062316552) (lf 97318121824421) (lf 97318121824421)) (lf 112713566560397) (lf 62129856913457)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688749) (lf 7231799298206673846292) (lf 62125695688749) (lf 62125695688749)) (lf 14698569875) (lf 3187075)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (node (lf 3691421737) (lf 7305703374689027883040) (lf 3691421737) (lf 3691421737)) (lf 69825364451415) (lf 3309881))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905424130181) (lf 5903633718300100444168) (lf 125905424130181) (lf 125905424130181)) (node (lf 6912860231) (lf 8781650082664010203198) (lf 6912860231) (lf 6912860231)) (lf 131407143297191)) (node (node (lf 10403111059) (lf 8265105201110486532124) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 7453151215494289850380) (lf 102815948431523) (lf 102815948431523)) (lf 7449731143) (lf 958547)) (node (node (lf 2214797321) (lf 117659824472116) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328720) (lf 7453205263087864905748) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12618104422856248672278) (lf 3244303)) (node (node (lf 12819095703) (lf 125358016593996) (lf 12819095703) (lf 12819095703)) (node (lf 12550824107) (lf 6494001601647080685604) (lf 12550824107) (lf 12550824107)) (lf 140202833862815) (lf 3342663))) (node (node (node (lf 112711552835717) (lf 92369177608216) (lf 112711552835717) (lf 112711552835717)) (node (lf 100616656707747) (lf 738665112659066888) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047094343) (lf 999907975907491910) (lf 7047094343) (lf 7047094343)) (lf 7047258153)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390292645) (lf 7305604284502109274124) (lf 97318390292645) (lf 97318390292645)) (lf 7583965261) (lf 958549)) (node (node (lf 10404224882845128286226) (lf 116560447045686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 6493992586751244533782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 10625756950164750401552) (lf 131955757547606) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 1071946878650482724) (lf 69823216705583) (lf 69823216705583)) (lf 193520556818512) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 891789699885613068) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8781505956480817807402) (lf 13624713411) (lf 13624713411)) (lf 1876069)) (node (node (lf 1187857) (lf 8486484142194890063896) (lf 1187857) (lf 1187857)) (node (lf 2751782921) (lf 7674701293364533772296) (lf 2751782921) (lf 2751782921)) (lf 119860593516738) (lf 140203907735759)) (node (node (lf 10256777031044749778962) (lf 139649252048936) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11879702699) (lf 8781505939988143390732) (lf 11879702699) (lf 11879702699)) (lf 5704933443) (lf 1720444884563640382)) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 6125039693076896153626) (lf 105015642841239) (lf 105015642841239)) (lf 122610245001371) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 7231754255613330292744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7453367415764194721854) (lf 125908377247941) (lf 125908377247941)) (lf 57731273252903)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 792726454291169416) (lf 999873891047030792) (lf 792726454291169416) (lf 792726454291169416)) (lf 114362968260748) (lf 1657386792662138928)) (node (node (lf 963870386419859607) (lf 139649520484396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11216124826914795094032) (lf 6051225691885624573972) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1531287650685304900) (lf 3482023)) (node (node (lf 4228112411) (lf 1835104) (lf 4228112411) (lf 4228112411)) (node (lf 1405152774043533336) (lf 7305766425083811184672) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 105785658228184424664186910) (lf 3473723))) (node (node (node (lf 92368641532036) (lf 3539325) (lf 92368641532036) (lf 92368641532036)) (node (lf 6641602578041397330052) (lf 7674521149379438624776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511682) (lf 8191246189211708604484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1071983720075411622)) (node (node (lf 14161240211) (lf 8486511165991677591580) (lf 14161240211) (lf 14161240211)) (node (lf 102266259734699) (lf 8781316788803793485836) (lf 102266259734699) (lf 102266259734699)) (lf 14966989007) (lf 811091)) (node (node (lf 10805780631) (lf 126455917625396) (lf 10805780631) (lf 10805780631)) (node (lf 3691421747) (lf 7231979442191768993812) (lf 3691421747) (lf 3691421747)) (lf 14430134471) (lf 3227925)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 747687705076613156) (lf 105015911211163) (lf 105015911211163)) (lf 140202699612367) (lf 3457357))) (node (node (node (lf 918828892453732493) (lf 98966247473176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127005875314855) (lf 7231871349203642138632) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 999913473465630800) (lf 5436383241) (lf 5436383241)) (lf 199018987405386)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 7231844329804901122060) (lf 11879686309) (lf 11879686309)) (lf 7583965201) (lf 8523800663)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 747680008495218710) (lf 3557072917) (lf 3557072917)) (lf 15101239449) (lf 3244321)) (node (node (lf 88521223381137) (lf 126458467762266) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911309487) (lf 7453340380972290916390) (lf 105015911309487) (lf 105015911309487)) (lf 15101321377) (lf 3473755)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 855777395541000234) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 891806191687614506) (lf 14161600707) (lf 14161600707)) (lf 13134604255219359170628)) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 57727649128485) (lf 7305793433487435923464) (lf 57727649128485) (lf 57727649128485)) (lf 42336231399437) (lf 1144046262788341966)) (node (node (lf 87421443301523) (lf 125355869110316) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 8781532961585907662860) (lf 11745452199) (lf 11745452199)) (lf 14430150867) (lf 140204310388927)) (node (node (lf 10805813403) (lf 1671244) (lf 10805813403) (lf 10805813403)) (node (lf 135802505322647) (lf 720660609754202138) (lf 135802505322647) (lf 135802505322647)) (lf 120410617757850) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063587) (lf 5534689829625983565832) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276964839618) (lf 7674737351848366751806) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768366002312) (lf 5903624713299868942348) (lf 96768366002312) (lf 96768366002312)) (lf 5436465227) (lf 132507191877809)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 7305604288900155785236) (lf 132503030849705) (lf 132503030849705)) (lf 14295916741) (lf 3227913)) (node (node (lf 6375858207) (lf 1884262) (lf 6375858207) (lf 6375858207)) (node (lf 171527303921688) (lf 8781505950983259668512) (lf 171527303921688) (lf 171527303921688)) (lf 123710025195735) (lf 3244351))) (node (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 7231844327605877866504) (lf 1368103) (lf 1368103)) (node (lf 117661570228418) (lf 936856481612562500) (lf 117661570228418) (lf 117661570228418)) (lf 62129454243941)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131685) (lf 7231799293808627335180) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 2023651)) (node (node (lf 10268876937) (lf 116560447045686) (lf 10268876937) (lf 10268876937)) (node (lf 12550840499) (lf 8191291198819703324692) (lf 12550840499) (lf 12550840499)) (lf 14967038103) (lf 3277079)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (node (lf 1532061) (lf 7305703376888051138596) (lf 1532061) (lf 1532061)) (lf 9371954918371161194702) (lf 3424597))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (node (lf 1035923583082487970) (lf 747672311913824264) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1477237857080344584) (lf 1957999)) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (node (lf 792728653582860428) (lf 7305649320498383061004) (lf 792728653582860428) (lf 792728653582860428)) (lf 132506252353741) (lf 7986667575)) (node (node (lf 120407194820755) (lf 116560715481146) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 7231979443291280621590) (lf 99517816152213) (lf 99517816152213)) (lf 14363033752) (lf 3195173)) (node (node (lf 725166411895472272) (lf 125359358771296) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551866527) (lf 8191237165519779430438) (lf 140200551866527) (lf 140200551866527)) (lf 1859683) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3539307) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 999903578733396030) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7305793455477668479024) (lf 1613893) (lf 1613893)) (lf 125909316706469)) (node (node (lf 5436088337) (lf 6862945485923151052828) (lf 5436088337) (lf 5436088337)) (node (lf 3288670217) (lf 8781532959386884407304) (lf 3288670217) (lf 3288670217)) (lf 1495237412451287052) (lf 9372026984762097385646)) (node (node (lf 118208171548823) (lf 8412670155297269645356) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 936825695286984716) (lf 16040452263) (lf 16040452263)) (lf 14698602707) (lf 140204243271870)) (node (node (lf 10537312397) (lf 126458065109076) (lf 10537312397) (lf 10537312397)) (node (lf 1107989974220161174) (lf 8191210137324945391642) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 69825498701915) (lf 3473717))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 7231790284410349322248) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 8781560010671462629438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526567)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 3020251171) (lf 6493920523659648335884) (lf 3020251171) (lf 3020251171)) (lf 5302214727) (lf 132507124760752)) (node (node (lf 1677910025) (lf 1474612) (lf 1677910025) (lf 1677910025)) (node (lf 132503030800529) (lf 6125039689778361270292) (lf 132503030800529) (lf 132503030800529)) (lf 117112082825364) (lf 3195149)) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814629402) (lf 909815092638990368) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 85772107743256) (lf 112709673787525) (lf 112709673787525)) (node (lf 10847144912192706764834) (lf 6125057697579801018376) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1035945575865442498) (lf 909835983359918150) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129454243881)) (node (node (lf 46732801122309) (lf 8412490009113151242280) (lf 46732801122309) (lf 46732801122309)) (node (lf 1351106279510458404) (lf 6051225687487578062860) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1712209) (lf 1859763)) (node (node (lf 32437673631771) (lf 1490998) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388643) (lf 7010483406417541988374) (lf 12282388643) (lf 12282388643)) (lf 122609976631495) (lf 3277083)) (node (node (lf 87046200935750735069642768) (lf 9371927891819419615318) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102266662387868) (lf 8781505953182282924068) (lf 102266662387868) (lf 102266662387868)) (lf 9371954918370892693662) (lf 3359063))) (node (node (node (lf 1216014783430770704) (lf 1245208) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1384489) (lf 765686710423339016) (lf 1384489) (lf 1384489)) (lf 113813212455107) (lf 8523735143)) (node (node (lf 7822122132367603810436) (lf 116559507521576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 7305676342096147333132) (lf 4228259887) (lf 4228259887)) (lf 1080987069898670284) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 112162668904506) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228309031) (lf 855766399552307222) (lf 4228309031) (lf 4228309031)) (lf 52232909840411) (lf 3260711)) (node (node (lf 1008894837821472912) (lf 126459138850916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298414) (lf 909818391173873702) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 6913024067) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p33684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212438346d590721b52394c8330da9002e394800a9ad3025c6b44df5877606bc18283e89a8702f46a14cb3816632ca662c415198937ce01782009be300a4051804c9bdf0c846ba4d699ad2010a3c6c8310f192d1e05282f500d12bce579818b03122b1a579caf3031a2d1a6f6c2ff1b270274195479386fe34923c3c7930f0d34de0d783891b2501fe03f85e51a6d37ae00a84589bd317cc28241f9837e17bc0fc4de78bde07ea6d6c51f0b2d366e05985028f771fdc3dd4d25861206bc6d6877d1a491e066cd87809bcb0e0c69a4de3861206bc1dd8d2507da1df63be883b0f6d2db61bf838116d933660168cd89bc302ec09a810c9bbf005421f4ddd838a1d52657c02d195d376e0dd808c9bb304640684dd784160942651c02f1945375618d86a08b03160464a4dd38156013203fc0a1097601fa3a4c74900fd37462b6804c9b9f02d46e6c4cd01191d5605a8747899e02323a1c07f0e861d1c41f883b0e661d54021810d04fe0df413a47c18eba1f026c3cd8703c9372e0a3828f0086000c12d4d459a8a01fa6e4c3031a49371e05a8dc493e311244f84dc5861e02326e1c37f04c50cf619e808c9b831c2c2da4d4780fe351c0874dbf862202326dec3891a6936ee1c48d648cd719ac64a474d8e9a01fa6dcc70b07d936de09d810e9b6b1d0c03f4db380fe1d0c41f8d629b6334a412e4835908e20d436a4daf850a007c0214dad87760fa26d5c13b012e0a2c17e8d349b530204043870b0d0e1a8c1a44d359aa21fdc3c0825b000a000c69a4d518e761d646a84d459a8a09826d3c70b07d5369603f83eb0e921ee641187b89b4701fc69bcd3703c934f6005807f1a7a1ca26d0c1c70739367e18a86a09b3b07242ab812a8f8f1ef43e34d9b8fee1d823a2c74500fd366618a86b89ad335a40ee4d97806e082c1274d9581020d026c9c0bd021936461dd82c29b1f144c2ce85849b1b070c6c5c313080536260e183a48f57211c3d54d879a961dba6adc0a705e2356a6c2c31104e9360e1888d169b0321543f5c8470fd51d2e3a5807e8fab211c3ea4d7f84d60e726bec26f073935ee0e383a09af31bbc2d187109aef0d4c1f283be9aeb13440464d73805601426acc0a31ab135c60408d1a9adf02ac0fb4785907e1e126b6c2090c62098a6b5c83b0ef935a63b7873790761cda6b3c13b03b9359603f8d470229358e3c8832e8f53214c3d44d61816617cc0ff473f90821cfa6afcd1f0659325636a8707192a20ca6aec71110a31c1c64a88508e631cc442887109ab700cc0344d459a8a1df26acc02900d1355e3a3807e8f8720ec3e14d55841209726a9c40b0a86113a395c13f1a39054e01581528e4f026414f813f00fe1d0c3a387270e561ccc3aa8d5180860004086479390821e4a6a7c4cb011935366a3807e8f331e6403f4d4b90761d526a4c09d1a41351e3aa8d4590761d1a3ccc749199e0432396c72d0f311d4641f87509a63007c04b813b1a3b010c03f8d1d0e651d7e411875e8ef334c43bc4d43835a04326a0c83f0ef11d76420875c9a7f01fc3ae8d3d90821d1269dc28904b607743bc883f0ed534e60ee807f1a6f34743b547578eae208c3bf4d35821a010c699c7511a6320fc3994d2f8e5a1e02696c31d074134ae42a8819908e2062694c78100fe1cb43a54d2786320b3a692c20904b5348e06381849a430cac68fc07f0f22347641f87429a3700c40344d19863a345e10582749a2b0c74417c20b04ed1cbe397882e9a27166c2fa4d118022343e00b824e995300bc654440189be12aa1ffc401010e0ffa686c6c109a21a82685c6890e3d342610a82170dc5341e0eb85e89a0b04841d04d0380c212ca0c8c1630321340605981fc99ff1bcc224854499fb072c201808b0bbd33ee663801899f31bc43884cc98bce1f5442387fa8f3b1c1c664879c99ef137c35c4837906e1b523b2c7650faf20f43eb4cf58fe21ffc3d84cf38fa61fa642987e899e302c41a04cef8a8a1f4c3efc8530fbd33b667486e299d720f43ce4ce9802600543064ce784360c6c1664ce586320b2a671c3170599338621784aa8a0f1c34356885110a620a227fc4ff010a141a66fc6e70a1614ba66ec00d002a10e2176c20d05da0b2a66dc5650abe034266cc0ad055a012a66bc4d3082a123a66ac0bf01f9334e1968779107e1e423dac83f0f69334622c86ff08ad054e055815300991f163e28ccf90461d5a666c6e50c3a332e3838805199320f44244cc7841e08443714cc589a6115a661c4d5091d330649683d5131d053605581bb029a07da65fc6b90d820c5465ec4dd011932ee0628528997306fc2ec42018156056402641fb840202040fd4cb7923632d61ea897c996717c426785049963021c0fe4caf815a0ab40274cad81620d1a655c2450c4d32862078ca08bb7133420684588baf176c04485d6995302bc0274ca7837e17c426785dc994b133422c4ca3815e0132650c4a30996121a64fc4cd08ad3276126823d0031326e23e8c998b06325e38387e9192b214c4214c9386360b3a648c2130595323e23e86729007211c4014c8d85be322e383878d1062212a644c6e10db209bc1d04c8788fa1622642c64718f9320e429885099031b7436c86510c960c7c13a4c7f8a36147400c4c7d84260c5c13e4c7b8b3a144c2c14c7989ca31d263bc4e709d6271263ac44908e9) (ReplayFast.packedGroup 6 0x2b8e5718f55168206345764ae395c62e427acc7b3077d3d5e397883896673afc2974ae39666063c5714f558312062c5604f53862e084c13b4f51806a01b27a7c67f1042215479e4e31858238c27a6c21904361b8a7a5c2fb0e953d2677483dd00d53d1e2f785de8817130c2058631089d3d1605e8d469e872eb40c58b9c9e833bc42474f3f861206dc6ab4f3d8dda1c3a79dc0b11e7306f40464f3788623bc42434f3581623cce0df808c9e63136c22e42e7861e0b9c10682ca9e5f06f478d4f2d9e5a2a1c1478bea9e5b0a84144829f14ed3cae290856308321b8a794c51f1d6d3c9e2fd861a9e4b1f5c40d4d819b021612791c4db0e393c8605980a515913c7e2a984190e3a18f422c4f1d8c8e09f278dc31307f93c663fe88489e2f0c640464f15817602f455a4f1380760062788c5c107fd3c3e3048f0d8e021b8a3c3c2fb06561e1c1614f0b81160214784c2771e0f003c0274f058d520cba781c1c1018e04c2780c5531dff136422e4eed89a63bb26a6c1a71a9a044a77ec1c3079e0c641fe4ce5879e33921a5c0a700d90d0e1a5808306853bee160867b181d3be628185f49def17e430c4ef58a1614c2779c7fd10b53bc628f8592820f03040be4101820e00340804eef8dba1882776c41508b1110630b8805103510de21b801108813bae41c872f0d693ba6054806c9dcf00d42538ee5881e10e2771c6df0c493b862cf85e89dbf1b3c2974edd8a3214fa76dc5191db310bc29f4ed79086205c3394ed5848a0dea769c1211da31c0c2b34ecf86aa3b0a766c703073d3b2e41c881d0ce93b2636e86230c4200ec20884389d8f0d541bd4ec5885e1892761c70302420e7a760c5311d7f1f6c4244ebd8fae1eb275dc76710913ae63fd85e69d6f05cc2c94eb58c0e0062759c59f0b0d1da63b481929d6314343f687d70a613abe18c84029d5b13a424e4eab81ee14fa754c6070c0a0062753c5190b210cf636c8590866b0cd419e4ea583d617d2751c6910d1e02340f58ea189fa17d274fc691011907ae0f981eb01193a76190869a9d37107c2554e998db2070c3904e97903a20e23b1c7a90ec53a5642183510f520f025f7c7cf0fdd2dee1a883c096db2dec5b6838317dd3a4e2fd86749d23135c34d4e8f8f86355a746c4c30ffd3a2e006824e9d1300d403543ed87760fb2743c48b091e103c2594e478166391a41bc1bf01661d1a3e2c54310761f1408a473d8046024c74288370ea21cf2742c18f00b13a0e17f83e8963b0bfc3a587bb07d12c6658e863116313a06014806a9cff0c5435b8e7d89a21a6a5bdcb6d16f539ee2e48e798a3e164273bc1c1018e05f273ac5d90df61c7a739c38102190d5e066835702f903b6663803701da0d9c3718cc70032181412a4e718a3e16dc2c84e6f8aae04c2736c17d0302033c2c845b38a8216ca321c63d0c861b8a735c60d0dc539a61c48df49ccf0c4c1a34e658dfa1c72731c419082e1b8a69bc3891a6e1d5c12d4e619b9610e272fc8230fda160a72ec68f0e39396e26d84589cb3136422f479d8f3a0dc272bc1c70119395637d85c10e41394e0e481289ca30c541a04e4f84fe013a726c37f1b91392e04585009c9315f40b44e478be207f2722c1cb07f9390e15a83409c830eec0d781669c7f0c4c0e58754997b072c65e4e3d815a01326f7c1c71bdd38ee31484589c7304ac00a84568edb1cfc3b64e37805a013a71acdcb087938ce006804c9c63387c1de469f89ba1a7a717c40d08ad32f61908cbc9c571364715474f8e9e1d02716c75704c138ae2b2845c9c53136422b469f8e361a7a713c3831a8538961a883bc9c47159422b4e21899a140270fc7a9108538762068e1b8aa6115a70cc40d0871385e00b843a9c2b331c1284cd385fa18b43538cd304b9384e2a181148d3f0c8434f4e1186fa0ff2702ce0507f9383e206845e9c1b1c6c2f04e0b998e0952704c71b0805381e1ff83fd0df63816190871c9c071bec38e4e0189b602326ffc19d00d137f638d8321080937ee6e487571a8537e63f386d49bef028c0274de187720ff26e9c02d1ba5372e20984110dc537060218d331a8536de37d85c10e3936d6428870c9b5721246d4c7fd0bcd354e05985009a771f444244d31884214ba5a3c02d0099214e09d8d42909f00cc0ce8b46874704ac381839c87370e6c36d83a280ff028403f484d899236a2425c09d1a75211e015804c908b025c6e54841834e34c241fc2ff065d20f62648dc0907713046a94837834e3782418c1a71b6d209e0d38daa8c371b9430d482589d2126a1b8c6e906e114d637385348a671b9c29945318dce14c2297c6e70a5d1876372861c8c2f1b9430b46198dca1862411c83d106d204641e88108fc720f43f14805907a2012410c84710891e8e41d87a28e9f20ec3a747ff907e36d23dfc83f10411ece3df87b28f431efc3d0478f8f7e1e3a3b4c7bf0ed11ff63ff87fc8fe31ffc3f847e78ffe1f9a3edc7ff0fb51f463ff87d08f9b1ffc3e647678ffe1d9a40ec8311039204e41888128f9f20c43e747cb90621f2a403c831100d1ca64298728902f214c40b480d90a620323dec7bd104d1fe63de87f88fef1fdc41247a78fee1e9a3fac8230fe91e9641187a48ee3208c3b8400b9082002a3bbc8410eed1c1e4278706909321343834845908a1c1a421c8430e0d20e642587069067)) (q (ReplayFast.packedGroup 6 0x123c26584b2a08b006407e9044a13f039c6ec487b90f622e2755c4311d55427606080fca1371b944a64cf599ea0f0284cc48f011204a284bc1c308053ae63f58eb8a12b148400c452d8a6a14bc1b7852ca12707a40465091883a123a821c7db10113b2e76586c50d8e19d47cf85889d97210c76587e92085423e20e840f0c4142360e080c702fd422e05985049e4b3c942984faf9f5e123a75dcebb0329422612086269a7713ac78c4c97992e34ea843c6ed0cfa1c32842c3f1073d420e1848de49a77143469d50818a5e151423085e6a0ff32ec371507d80320d9483dc5230dc541e62b3811b0af541de29181251da141d601d843ca0e713dc743507189ae1afa837c4490c6541b6411881b0ce941ae2128cdea0d3115c32a5067886641961258624a0c7208c40d50618dce251282fc67d1e7941760dc808ca0b721e4224887ca0b31094793487b83ae21ea82bc31b0d794136372904ca0ab198c7c9505386361aea828c213062e0b4a827c1b903f941362fd8eca8ec71d8c0c947698dce03743b44f1f8ab23c7a737c1c91cdd36f63768dbc9bcb0a3c6f24fbb85fe3eea7c4c4231f113c160508f048f8b06d43e243ed860a0fb269bc3091a6d334e1468cd2a09702bc423502f8dbe40ba809c4df20252e562358b949f6f06c47db4f3b86263cea7a3c1bf1e8d3a160118e849ce706cc7394d91860a364241fc09d107d20f60db883c9adb0c1c6b64ff7838a3fda7f6c1c51fd9412632b8ef69e3b0c7c78e4dfd839637f27a4c0a91e91391e0df8e469f7f07147df42ed86320bb26fbc0291bed324618b8c90a08f122c2448519208b103c29f50438d9e1622820c1730b2940fe0418085059a005c244503d89ba0c6c0464e1d89b2387281dc4e90bcd40e63748838a06f08b4171503582e6401a819c35d0739196e32d82271ded40c6188827aa05f0f441ea8ce69bff02946ff502d841609e2815c6df0ca140a609d86528ef309843bc8042a04f1b841d04d83854e360a812c0a900dd408e16b8deca043135c18d869aa03f13740e5871b0bb93eae1048faaa03b172c778501b806e041280cc4271e4d405e37986ef140d4056331865d13fd404e2348c4ca0231c04301864aa01f275c21389c89f7f033c7df500d8eae044a805c2050612096a740c0a31d01402601580bf029203fa803c5190b2540160e28106a0071b8c6e590018c1600627ffc40d193d3ff61098ce29ff70c241bf8d449ff3051c04b80429ccb100c73283fc9fef13542c785dc8d33082c13e46978d2e022c34c4ff5806a01a27f9c01108ad3f163188fc49fe314342974281840a0a0278ccf190bd53fbe2f6857d0bb13fb62c7817e85db0f0c1764feb834e02746a34fe98a521b8a7f3c56f03ed3f960da8c518a86043a626cc4d08de11c46324c4d989a11cc6284fe38a1637e202dc0230126016a7f0c6211fbf1b7429f4fdd8af615e452dc5170a7d296652b8a5b08c229627edc461149d2e562338b949fb30e244134f458c0618826dec67d0c6536a61eb817e9aab1b8436d856698d3026414582fd0ffe351c399800100852a9e1048db0946b0c0c6aa428185023f3a24bcaa7092e28d25cac46315352b9e3018622950f2a1c53b4a538c06189251dc5f90c2d194e1848dbc8c9f194c36b864e9473007468e405b831e016a513ca27172a06345784a27831e06245734a258a2e3b623a7c1ad1e89187630e8a3b1446062c51c461d8c3a289c0c68a528c3b063c0c48a2481c308b430e405b80b61d3c0704a418a1633fa51fca4108c228fa602c46908ce2aba601c0db0a6928de09e8a36948f291c09c8a3a9647051c0a2813f16452ff66348c0317fa18ac6024c699b52319c3168c689b5318bc3188c7290b71c446d4885a950f0a045434fd78c0619427eac2531fa70f641284df98de637e467f4fd1801e09d2741c1a91d053f3e17e8db09bcb04fc6f24fcd8dba1b8410e4fcb85a60f541664fc98ab605440954fc7840a3f16185825c9f8700bc02841ff811202140a781fe9a7306a469c4fc18dfa1c7a7dfc58d03093ef668482749f770a841974fb987ae01a27dbc57f02d136e60db830d1b713ed60d680bd02293ece0da874a9f6306cc05d81391ce53ebe2908fad883a1b8a7d5c30304c53ea60d981149cf7120473d4fa7886a00dc3124fa58332041a7d1c4d7083a12227d0c839103a19ba3d8c7b10fe216127cfc81d0fdd3e7674384ae9f371a247ccc6f90e393e5e28b8f958e061b8a7c9c4251f2317ec30b4f8f82421c0c7c6c51f0b223bb42b34f8b837a3c5a296c6cf0a5a186a7c4c6590bf2185c24d8f878fa22022772c6230c4200ec7724f8580ae3e0e41c87cf09413e0633d84418bf611043374d3b8b3e160a412cd3b10493dfe33c85fd0cdd377e0068dde9efb00d40384f7b900a20b25e4c38117912d76160810b16b93de637a85fd1929342e37c8d0a9eef107c2584f758dce0d4c7b9c3e51c612b6e1f08e3095af3dcc56d849315ad3dce24a849717093dc62748daa8bd33c642f44f6f99061c3a7b6c6d51ed71f6c2974f698cee0f8438f4d639d1a358a7b3cb3d03162ae23b4c7690e0d3d962fd86189ec711f42c14f618a1a14c27afc5fb058211f433a47dd8f421f727aec01d00853d6e41c872f0d591ebe40e87ae9eab20e440386169d2f20743384b919d2e19c2576c8510e1d) (ReplayFast.packedGroup 6 0x3c0c0ad513b8a2e42aa89cc0850bb144de1b18365003144d6303821ca26344c44af51338b3a326a898c3a910fd428685084b0a25f0c3c166512d90861fa4643512b8dc21b641f9839ea253103c244512786c6181c37151258e0209bc301864c9afb1c046be512389a21412890c6510c9a447e26d8456a23b331c12746c98cf619bc364870e893b13a402b849ca23700641b19002a23308b46664f8589ca3e1288bc1d70bd14456207848c8fdb15143f187eca227423c2445035866e0aba6cfc22d206923966658f90916b367c35c449f86221aea1c3c387093e239445a50818db639724b2c5fd13fd22ee67586d106e122d624f88bb127e127c4b288b508f226cc374908092cb0f5c4b2510d81de15e287ec70120c7182c3714965870e127c87e83d50dd211e4856867720c6146c4b2848ea0c711e437490ad0cee210c3f488210ff6418c25186b8a0c711e429f89a9135e31ec83184df0996123c00a801101fa15ac2f3859f13d1418e83184b2a21700c40538068a203169c2cf89e0a1fb127c45a89b2a1ef019421884b2a1cf13942f348e587ae2392870c0ef1fc123961ea88e4a10342b433b89652201418e01890f700d1239683185f511ca022488650359066264e675880506e2442c30d449f893e439c49f8387093e11e421785190a7e1ba40698f450b2626dc2fe90352102438486186770dae257c3378ec5069e206c10f8992a06b43b44de48a78c0e08e4311449f870e40d41ea893f1366127c45e8479206a14642c9817921fa1ba44d7891b045a20cc42490ad12c620143fe86771e4e420423689bd1e32179c0eb85a310fe15ac4d2449f93660e1c81a83d5127e1ba424f88c1114e08b4419880508463c9a24fc9b30bf60f5449f8479132e246c02b822d0846127a87ec4f721fa17d2888c6ff0dc543f62b790fd03ed443e134860b0439443604284cb1fcf3f9c2fa510b883e034c29f5109912a15ac4f151078e02400a882c51921cb00ec01b853e9a5719fc8728d2b1e790e1e1c389a0a2070d741e850b3a1ca34ac86d4f6b900e196a792c4251f263dac4044c978a1a24de28589dc870f24dc1c388b4926f0e1c64b89371e4a1b9c23c91010cee42ca880c48f081e1c8c1fa83f7011a13ec35f80a7096531562728c54a1ff17dc31046118c223252792c4f321ad325e1c38c9720c60f5479250638996418a472c48f11ca3a1a86dc67f0dda1c3286cc50d1151433e13790da992f1b9c1c38479137a26a464b89aea0e70db464a506389ee122a792d0d9091617d486c848f11ca41ca4cfc6e7133720cc4028f9292cb13cc35c4963845a42c24acc50d1d8124f60528068926f0e1c45d4931916e42d2472c0111bfd22ee86c848a916b423c86c848e9167150c56547298a161ca2452d0cf10110e1e4598481114a420433b8691070e22b487f90c31f3611e445a899f133602342fe86f5089213ec337881b102218cc33086c1067e23ba45ac47912ca258c2fe808d0de6112433784fb1036204431986610d820cfc47248ad82f20fdc2c9863b8db21c821c3c8a521fe1b9c840867707ae430c7cd8479070e18ec45a88bb115a142c37b85fd20c518ee87f90810cee430c7cd80dd0c7626dc1a786e70bfa1bd4337881b1046142c4d2463b92ba25642fe850b1e490e1e87f90810cee430c7cd84790dce24f449889370bfa1bd428584490cde206c3f18811104615241c3863aa1ff1bec80e90e1878a1c82831c34f20c619ba792cf250cdd42ce85689b2a1031c8c38e86d9078a164a75ac33f0d8136662fe867f20dd22fe313862308663ad2452c9a111660f5c24088a509ee17d487e90ff0aee07b404688b79b321b02452c8b3114a0f5c86490e10dce120c23c88b7117e212441c9081103a22d4872851f216622ea6cfcd9f0d8142063fe87e70fb61bbc28585a3210143fe778856d02f207da87ec0b10d8143ee1ae90f98e020e82875c21f0c454386452893f01ba26f423c86e70e0e212441c87a10fb6207429890e50da626dc8758370a167180c57386ff0c42331c599c433003122e604381f691531b9c59948a5a1c20f541eb88b90dce22a4452822d1072201c8598f2691730f5c45c50f7814e1af2870c93f0dce26cc41987d701ba438287ac4f70be943ce2128532a1c3109429a50df8dc20f427c3c4f70d71245e19f8337011922ce87389a1122e11e41eb88b921c222ca24fc49f1f0e186a48bc3d508f2245a4c9cceb06e1245e37388490fa2245c8708996922f264c48b805721bd43c626f86770d7d43be01980709dbf212441987db100a3b7c30d4fad88363eb2876c839103a4392875c21f15cd43a6380864aa1c31b9c21390e0a1cf423c86c8488a1cb17f433f866ea1c3212485687d10cee4382871c057093d438667b849aa1bf108424f5019900a406286ec4d70119436e3809032a1b3132c86bc4d70d71435602b88490fa2127a869c4390c4901ae019806aa1a302a403550cf8fb614d2866c41d0c19432e76881210af541c62659070a193149c0bd8592a18f13947c450c589961222861c3f321831bf439050bf9d7e14d285ec6ff0c9542ee1ae8f0ea173168c2f450b7882a134c24450b589ae1a82859c425117142c62fd861999961862857c3210d7d42b62fd8fa0a1571bec37150a982a20aba853c0e9003142964028f26a1471bbc2d38d5ca143))) (q (q (ReplayFast.packedGroup 6 0x472c6878e8b041e093c380827108560e841ce86510c9a448409385610d1a446c2014fe387b649541eb925b09ee25dc0f885f50ada166c7f1525ba4aa0f5c4de897724be07c44d089b724ba496c2fe92699ce248c292dc9b724b626942858cdf0fb21f4c3e587df18ea33fc689c4df1a2549568e589bd135e25dc93489a924aa166c2d18f8f134949a62cf9254a4cf082c6824e9585823a52932c3551e1d498e01c8199087210442cb42df85820b7a930c5b71de13b5e49f89b712fa265c4d482c10dd219fc23e8ed6a4bf444c838d23f20e149764db866111f5496e4d08421132d4966216851b0a7d495e847848ca0f71bfc83d5255934226dc86d86e710a1245649089250a1a2452929cec90b2241c488950798c0e41e2928d1f11f29493e26785dea39f05c48e75143861e0b3a7cac51f1f292e065c09142a47f022c91f524d861e0b2a925c2c10779343e7a28d0f15cd45ee040917aa49347cc8fc86baa48f07040955245807618826cac0871b29343e01d8d0f0871490e9048313068149068fc8e50a47f02141a0517f841a0b42107c6df041e45fa8e9c1c1018e04a2869c1c303093a2e0098e8a9993103c00c496d801e005c86946cda0c233244b686cd1292483c4c3496da47e167c8e983e512d948fe4c383e512d51b36664859f23a635743668e30a3eb0c641694cc9923a249449091f5199148f69038910a47714fc2b486d90dc2147463f856f041648e61d0839d038e04aa91bc53f01de25da91ad179184948ce4e289d322b227aa8bcd20122f146e604091b89fc741844d0893f12fa26dc7f189a4a46341844cb89a9127e25f44db89a108420d44376850d1ed941863749060a393405c8e44fe386a217f47f1522f82423414766922d863a09da8a3d1470b2d48ae19086a0a453136422c5205a40a24ba913c5430e9d41e636b86dd20f20062612c3551f293086908891a87470e8c1cd4a85950a30842328c24a44b149c0b89225236b45842cb4937a36a24da912c59302e20062911d1b5126e2742910c16d0b25487e838848aa43b156c0ad51f38d8247cc35d521b8e0248668f886e296db25d44e689f508fa2db290bd1ff0dc5484690889a0a42b205c338521382b615da908c95f1eea25f2737ce6f02b5483e1a88e30a41b0e84905c0cb0dc548260418081080542fe37390bea40f0b0449a520585822642901cc67180a31ba900c70320f547fe1ac835b003147c61af91f0a3fb47e435f51fb8aba154437149159256245448889210bfa1bb41a886e91ed947e604180850d4147de2e185f4a3eb249c2cf8924a3e7134428051f186c200628f7c4cf0a0147b618f8276a3d7175c2cb816d0bbe13748f4c4cf0d79479e18f827ca3cb25f41f2895e93bb168c4ee51e38cfe26320f4c16b01c607a40d051e18e06148c1b086e2a3bf144c2d38cfea3bb04841cd51db8dc20e728ecc57b1da615c24d8c6e91d2926664cc89b0a3af00e421c810306aa372a4bbc93f11f60eb443f43ab92be23ec1d5887e92af25dc1f28956a3ab049c76851d39306261c4bf8cc9131147464d4859f135d25b64b5896112ce33244b64f2d9e5a0a94150829114d9030e06180c50dc5424e1b0839c9af707bc84949ab837a100a4d3c39d1af6100a4ccc9a7133226ac4d1859d1991473e2938592a39b170c0938566a3970e9c49f4e878a4a12225c2c4af1d0e11fc6614b818dfe1932525cb85149611a45c051c98dda27928e3c22d045223828e2c40d08b5470e2fd866ea3830adc5a382b0a37f196450251bd8b823e6a75bc5bb1d6d41be33c906ea2df45bc42151bb8dde1bc44b451b9810a17828dbc3f50d221c7a751cea30e3946d62868513139d406632b8679203146ce27c84f101193e7e7cf8c869b3f1b946cf51b18cc627ea8d7c6ff0dc640063049000a35b43f400c51ab885214fa8d4c5170a7e469e01d843b002e09428d2c6ff200516163698584a26344c449f51a3846e090c00c47298e522002411c34f0de2208a682c7031a0946862908f0ea33f1a247cd86bb216338fc35c50198dca208442190b11056205c35782d7231d3dbe37290188dab1bdc1a786d497df2fbc24d48299ede20a28cec7490fea16b26c0c6ef0a26169c6c08710a0932014824519b8f9a2022899c5132265466601b8dd6a32f1b2c2c2519589d23c628c9c41f0c3546461f08712a31f17ec33850d9884a436274bc8390bf63a5a12cc5fd0dea19e412c8634a31b135c7d6848ea317005c29451898a66410c7c851878cb23bda8c2c47d0935406680c883292c71b944b151839cc6117a8c0c6e521613ef618f8fbca2ff188401d824ea2fb02142ef517b811214028bcc521193945de29090aa880311e4200517586521aba8b9c5210dc545c6265848a9d3711e474d516f8fd21612664c42109ca33247f8516d8b46421a8b5c59b0acd45a621088a8a2cf107c4545165901a20a28b1c20b0ca1458626a8488a2bf108466f452f8a1a11f421084e50a5e457624d915b8f9e1f628acc42121b1455e23685e6a2ab14342c25153801e005c21c4f0d8c063c328a8c59b21b5453e12386269e53172c794514d8c0e08e4312514b8022019421990a0a2931df41f443a792be0e9c47d514789aa177a8a2c50b1151450e22b864e9d73363c2ce8eb8a28317f433c8670a21b443429f513f8ca2192c136869ca27b) (ReplayFast.packedGroup 6 0x6e40598d4ea4eb06e40be4d178552345a3a3c0af03961d1a709c1b51c251f5605785ed23dd1f263ea87c8a4e3058c6c7526d86a20efa62bc46518ad49a606e8534a4c704dc09a8a5ca4bf1b7c36b83a0a4b703d42b852578c8e47b2782c3011e090fb60d783ec9d0b024c742509b8dd2426a03fc1ab00fd2136186884c9e6f103c79b4b1d83522c72721c3151c85212e17e884aa0170dfc805525385fe1d2c3968fbaa4931dfc39c804300060972919c4f7091148c60168cfaa4231b9441051f78b8217d28f5c03919ba03fa8ecc6f90d2a1c7a8cfd19f1a15473601c8438a34b171c2fa511b816635d274fc68f1d3d43fe24085908ecb143406c85310eca0642870c3151e6932562dd85f486db20cc3eb853111520db420f90ff192942d62cf8cf88ac300d401c81a083ff020c042869c82d7021c044869c81db0f6c1ee80ed03fe1584217816a8ac313dc45b86b91e8a42d4255416b8ac203b40ff84f7134e229c215801902d643842bb416b8d820cfc45b86b903e2038c2b685f5197e13740b581171dae1a845738603054e4482870c4f70d820cfc45b86b921c216fc26b85f5033a12ba870c1eb23ee02320ffc56101da269c45381ff085e155431086dd214e14fa85eceed194a12aa0ffc1ff0af541e683c8083066e013415c507984fa4a1c19f82b098431c041378915824a0e822eed1f1240107fe07681ff085e43820ffc56101da269c45381ff0c421b7436f8605122a15840ff86210c0a1b7c36e88a701da269c00c80e31842158431089a702d6031c2b886050dae1b747a290bd095613cc65285dd20f1245600c80e3239e05c406885970236045c24085de83ff07fc30f86df0dba03b421583d70ac222fc07189151843034408d8570922b1b5c36f80c7122a30844de50bd99ae330c2b34ee982320e8248ac3a1073e09ac84b41ff8ac2188c076842b07ae229c4d3801903fe107c77489150ae2038c08d911b0952213c36082ad02b5245606680cf0dc615c438186ff122a26f2773c4550d1642f248ad211122907fe29381710b2e3b9c2518481116e07fa88dc0e3095e07a40d084f309f602346f98337056e435e18f86ba9dd3128c86b848e9daf1b6436d80d09c3310bc31049a78866453a0ffccc903d202346bd833f24bd03b61ee8561114e03b4948855503fe269c00c91cf182b16f42f686c1067e32fa4d3c56103fe229c07692910aaa15bc89891d9134e30543018998982b0f5c45382d108b626a44d2891b136e265c4be847d08920b0460a49a783fe15a407641ff8ac203b42aa9291114e496c2b080ed252215540ff8603134e44c44cc8b6da3e23e5a4d3c56b223626f24ccc70104de4482051c0a300d907fe2b080ed114e0f5c16881ff24920cfc19b89a7251249b22aac605085a18820ffc0ed0ac244c42b580ef24ae0f5c1ff92911332492419f8337055a0a9c036926d227a07fc2aa49998ac244c492b83d707fe229c924833704fa0ad40a885559dae2db2076c561114e3b240768f4515ce180c70c841f19ba091c772855507ae0d9c89881f1234a26642cb923124c6066c156913c933324dc4d045558872103466e83d706ce46942aa85970b2205b48f585df054e1a2c3274555a2362662076c5610aaa03b48e68ee924a648cc35d86c123f213d493a91c0a4670f5c76488a7066e48cc4d3819719ba33242cb52538aaa3ba42b080ed239a07c4918923387ae229c19f833700da269c93b8cdd1992498a774c3d7137a3b5e76b891a81db15540768ee924631b042f692529dd303b42b085550d760f5c36084f50d420c7c15b8087239a3ba489881f1137a055c0d0818519ba18842fb923081db15842aa913107ae47343668ec9067e0ab4036927f01c615b438280ec8d9b189c31186050871155692483d7239a158445383370aaa18844d3860524b61b328ecd25b24ad15562b0833707ae15c48e68ec9114e337421c8cc90c0a103431182a723b20d9c6e585550b221b364de86cd246547362b08ec9114e0034123914f006a00bc31182b505721b5c188827d067e49c41eb92790aee49a427a85db239a0232934c9bd0bee1ae47d19268a4e315844538247229e00bc15c82b5062209f431186df00720f5c2bd92710ae14a4621a914ea27b44f40d0528fa12e0e6a4d3c6270c420a9c4d35289886a10b42b08337011247c42019289085a10d48f88019251e15e40928ecca51f0464946526d8d4249b2946c39b054e188c945c6df0dae0e7a944c6070472099c10e5287809a0ad2942cdf305693ba60368ee923f94a0e1358402a5030474201527f83e206840ad856d1e05191632286e2a4fb055c15b527b8bfa26da93bd277034149e60f8802f0072056c0d0811d030a49de0b6808d09ea16e42fa4937926e22a293ac26b0d413866573860304de49ac1238e18a3b315ec2b891d923ba49ce0e58402a4e30484766926f9356056a936c5010d7149ae3808650a4bf012405b456187ba158290cc70118fe486292ec5190a3a06124f5c6070476188a4d3c6df0dae269a081c0390205277688089dd13d5496e9128018a4ab06f40d0496d8c0e25b291bc35d1a0945ce38191729ddf038c6ec456187b6158492a842f246e10bc77752558ac225dc2b78561137a25dc2b5911b935e24fc4cb89a50dd23f8e2728d0f8b4636aa2b0cfe307b62b9c7a2803b0c06)) (q (ReplayFast.packedGroup 6 0x31c095534f839204aa9a6c15115654d2e3178acca693003c00b8217042a158c22b8085009d22ce65e88b2a68f082c1548276a59f13149678acaa68b4cf45645343800a096a9a0c2ff15814cfe1058fd4a67b11a42308a231be62b0a7e8cfd1009d4cee2318ac2a673135420d5337823a0e7a99ac13d1a854cce998830b0c62131c01680af159a118c0268ac31be6054455b8ab3013a069c1c18d44a6630a345665129894644a2997c09d03563342967c4b90e8e2b221cbc397157a19b4563858f19ad0e5e26c81cb06323c5c1e780ab1f7e2adc0d38ab30aca39dc781839707ba4b3a669c37d08093346316828d05db0bf46d8828104122ae41768abc82231054269862d051a3c5c55e8209146a334c3bf82d7199e2ae485b84a3158611c45118c9f168e4c7466885410a3e04cc5599231070602e40884fbb837e13645668fbb106e023456480ab08e6288a7ddcacd0c8e2aec146862906420c6c3468ac1157a28d46b5879519662b243558fbaa65b0f5c0c2532b88ce2b32994c29515714c9e396832ea64b071c9928557025d4c96991815114454c8e2358acca64332bc1418ab8a63f156c22b531d8ab6327a352c6a50d4e2b2455f83131b9d4c6e3188409098e113a98cc5ef0acd47a60468e9f23d239728f2c33f0d8202bc15c497992b60f944bc45638ab2153c371455f8abe158c6844d67a63209ea5b3d1e513792b5604b8d6695a32b4416d82d715a92b4656882d916cd4c6634c82b8a62f268445e80dd127d4c568f88ecca627191c79853118276044a807d00f13fd48560088458a15b02ec3cc502b8b8a39725e7c1210ae12c8e01c8104950f070c0684a77805e013a536c4c91081298e207843c94bf298c5e782a514bd298e14c829b14ed23ce43388f303ae2282523c0cd02f905865438a6d02c2291c5438a6d02c2298a536ca87052e0a741438a6c948f0a3452f4a37964628dc5234a9d88d2118454e4f67887a103c2574c63870221c2626cee5086d2aae555846b18c52cf630186891f361be459e864a978f145c8884b8d89d217aa59fc50d01b214c259ece1d1e890ece37290ac803b024400e80430e721e941d94b2f8db61b7c325478985be0b0490a878895d709bc15b4ae988d6313253dcf67165d28b65748b8d031a2cf20b0c29305460a745e3415f82be058469e4a2b831a2baa513ca27167d28a65158a7b14520b5c5164a7b85b20b6c5314a7985561aea535c6db2055185655c861515852986535866d14f11f0641d87c11f6d28ae5158a6105ba29ea8c9c5090d9e464c29f530f84de0cec1584fdf885e3f7c76250638df2418a986c0150a4a4b062cb92c10b214c2e25984af083e11e47c053098852120c2585307890216e42c85065886a4192982c60704763b127bdc6631ef5380e2e58e02a6070aac0ad53018706361a97fc5e50356079297ec58f19714bee25280a90996140a744c733008512a62548e889eab17e47aa52f98ba6397297bc8c501b622aa97ac6910d754bce19b826b056d4bc687086b8a5df1a3435d4d1f8142347a976c35125d70b041e052a18de20f945765031a54240c435d52e98aa63312973c3fb0255106e20d858b091d4b960618018a5c70e741d081c7241a3e5c09552e187e6433a96fc59725bb40142c852db9e9a0b3270bc00f1c2d476e0188070a20f090431145dd8bba0062870c4dd21c1427e37d85d50e4141be8f8910697d71974837497b92320b044bd4a8797d62a1c5334beb97d60a2c1428bd897d72f3c14a8bea814714641ae817b213d00a601480a299df337c2858cee9ec7144c7b15197818203142c945078cae19f4376850695c313dc25549b9831e0624570495d8612098242cc6d923b5214616a83b905951c3e4dc897b07ca2572364c6970d36137439046c586360b4a361c6c3103a19bc36486c510a11b0e42c88390d861c3a636c4cd08b931862cf8c830fd2465c3864c018846185a243c593090d2fe6373882097272e4c5ff8c5f0c6231b25c9cb9317f218ac6004b938c5e18b46304ae595ca06340c48aee95cb2b940c78b92967f2cfc5624b3196622aea96ccb3503162d0a59fcb4503162cda598cb3103162cfa96bc90911c608b4470494d844a089c4a652d5a5aa2424331890ca5ab19a43338a008edb1db40f352cd803e4b32969c7710f2d4b461459248a59f3d3416552cd852a010a965c0810112140a964c0cb026144a62659128a58f11a459452c582fa4af600692bca5870d4c1df52c1838a05f295fc1c9025d28de0a181cf164628da782c61f2535347e1808d1f1e091e1e10382d70f0d4af600a843aa577005c00a83671b95361e0d38d86a573069c09e8d879b0e043295bc2fb05ae348295ac2fb065d2d8e1bf8b62a56702bc02952b1805a188412942eb9ab60bac10e52af84260c5c13a5247818e491a66ac02b19a938ce097812d010238ca956c4d3082a117a955c0091b614aa62079160a54f132425e85e6a54b16ec2c952a3817e04b2950c31f04f54a7e0e3812ea53b4a548f88d04a53700ec12a529984e2093a94bc24515cd4a5630484530ca1499e1aa9267245d4a4e12288a71956188c1bd84130072039400c52898dba164c2cb841d22c13dee27384230d5a3dec30b436d8a160db2943c81310b149fe18f82b0a4f3208440752778076332273cc5cb1cf13a5e3728e968167) (q (ReplayFast.packedGroup 6 0x4f4353809d07020cbc3ca87911a961ed46a183eb156a1c2c9d44743944604fc5118ac1061a318c55b81b9037e2ad456584c90e86007c55c82a7274a026455f4743837e2b2c38584c903723c5455a830d04fe068c04480811a3a026404d8abf15920e0473987590f760fb46dc8abd0772084c926833b1bd1157e0e58acb1f66288c7c5874314da157a7d9c4c905562b3455f83010d4e02749938fb28e87072c56584c903862ad478a81a30112021c51180971f16489c3a18ac49f173e2c566537f86fa02040438275255e09ec1058abd15720c1c9888a6d26fe288a988c3811581318e566841b94460a94560838108362b3c51180970346318c55c801f1b82010c55a8733038a1d4456593110a82150c9898ac498c7106c5678a2318c64eae2358ac4a7530714565441b9446025c20d8ab5038a3e2c1528ac107022b04565870b012e068c6a887bb07d5318e631837d1446025c10581a324ae09fc900cd510f4e0ed220dcac11f16106c56284c72749157e1058ab88837073c084815d039a3e2c0448a232402005c105855f1572117c14e864910823424261841b158d48065608f8b14464e9425e84c315922b1c9008ab9003e0a741c08dc0a74f1a9c1975201882a02245118c6308e22b0c01d85db199247c4320920108ad318e0e781091582056c63153a5817a068c1c087989f1702240408a2300ea0c1c1868301157a2b0455f8f8b038e070c0e58ab715663c54565813b27422ae400f829d00861ccc3a888311fca15045628e2f274711c456153a19b060fc417347438e9e1d0c2a080211c5e2b0a744c30b0c5a36c43ff80031d1104460468f17063a0c4c55e8abb157e0264238847315862b243368ac702223282536c1bd03962adc5368acaa6ff09a478348b3809e288a182c213157a082c55c83050c8e4dfc4598ac4860b084c55e820b1572150400b939f158a150c56584dd197a1c6c0e583051e8e4d6405b539f89b6117a9cec1c702614bfe2358a22a56f02b4155831104ee013c566802f158600443148ab31be62adc9c082ab06220df409e846d08c62b2456286471b9e327c3208acf0a82154c2b1811315960e343ac8ac10fee2132875c2991571376e0588dda9fbb026c0a392fe99c70e443718dcb019631fc2944b7b840a4d2c12f4447888e256e9958ac892270a6c5664447870237cc55b813d034e111c55d820505060c2412d8d370efe2ad466787b902260fac2a085430e122b2c0e285ed249d111e1c08df3156e0f840848fdd158632a413f82ab157e1d8c22382172516244c16b8ce315791d8e04e82ff0702087c09e81a705aa0bdc6f682bb0f2a1e443cb8d4b0f461ed43b88d43075e0fa40ee876316f5111e566827f070204f4875844712b6198c41f8919876a1e943cb4447813a09fc1c081a704de111c55e8c9107723a0c3dc8797202a20fa223c2d7256e111c48c539b87022aca9ccce3715714e5e9cb8ca49fbb118c5664df39be62b0c566815908da2b242f98fdca72f0044027539588da2b0a716ce2d02254e4e2368ac8a72311c422c840d15854e3e2368acca63f0eec0b440a1959e1aa425e80a10c520be40458541263e2acc0d9938d15760c5c55e8f4b0fee1a1c3859384a71b06cc1c48d571aca35ac0028262a63f114c98f538b84120a047e78ab904fe0a2c71b8a22a7130be4188831315762b0410483891f6b098c3ab8fb4a70f2b3c26384c9158a4e162a98acaa70714145645381834e06a4559839315814dfe3238ac5159a023c042808101064dec51180af01564da45648ab7157e12e435582fb05ae0a5c6af937d83564d44565537b8c8e4dd29bcc3930262482e064920a860b02b4511801f01622adc05a8ac9011e020c0d3813b26f22aec18284b709724dec5638ac504ee09f4956827f06fa15040218d3326210c1604780ad144602c455b9379157604ec0d3801f010a020c9bf8ac526fa09dc13e827f06fa010c4208733060a1d445608113071a0e542a09182a6ff02b451180b508d22b229bec017010a11629bdc4b7097212ec5638ac51596157c9565379834e0c0c6f24de1826604ec0948ab285870bec16b8de105854dde3a8937706fa0e4c559813f02254dde6429375a6462b129b9c4bd15914dc62cb85e0879f0f3c7df81cb06320ff41c683951cc61b8c3209228a6df379455d536d8efe333c1c18112a6d7001412e5369815a023299ac37d07264cd4559536787724d960c3817ca6c702d44228ac8a6c306a417f87fe9a7306a418287491a721ee40c38df507d22ad41dc817ca6bf0f54362535d860a355a9adc077097212dc25d84bd158a2b1c5658acf255a43847dd8abe8b17054451184b50242162c56484b9158a3676717884588de2b0a2c5c151144601dc03e84b5024204740998779158a4d6c26284bf098e2b2c5638acf0bda21142ef85d915761bf42c58391063e1b8c0468fa30c7e13ec364477986fa38bc6368457158618a43808e6300420e4455d828f0ef1211603d807d096a048408c811d06fa4d6c5608d9d156e17b42ef870907d61edc39b8d6b1089371e17e8303157e371c55e535989a24d629adc121023a12d426284c715962b3c9acc71b0bda177a9abd2cf06422b3a9aac415193d36760a78d9c9e27372c7895353a59a010c55c801b0416008400c8dcb15854d460d181a7034a2acc55a81510aae) (ReplayFast.packedGroup 6 0x2d1c30a800f0022006c55c8205089609743bd8777045e0b5416b8762889718a4317844a84571a8c115444b994a2b12115c1231576057c5118acd051a112c11583250561112e6f98ab7013a048c55d82fd034602045a38133065e1e546a58d6b02a22acc1c1934302190b9e0e58c51158108ae0918abb05fa2b34146815f1446068c0408ca900a6013c71b8ac30266004455c820508c62b1464f8151194a1504559862926da09720afcacd02462aec149815f012e2adc0dd81b9037a2acc55a8ac1071249341158d370eb2333c0018d2f0e72112c314895c837f1adc282415fa75649340918abb0526057c56581bf034602247448acf0abe11c46d7804315862ae400d80031c5e10342ed86ff0a9e18a431e86e31b623f3c89b8303157e0b9c55e455f82462aec39987370ea23cfc56081c703862acc7138ab4837f048c55d82930112020403b815f159613142608ac5158e10542388ac3094645ec919850282bf048c55d81a30392072c0df8ab302be2b0220dc2d3091e0ee4724415fa0522ada091c15f02462adc6f981bb14da288a1a2c47108d62b0c56286470bb5048e0af812303460d1451182ab027a2b3455f8ab3013a071c0e48ac11596106c56484bb0d56494a20dc15f068a288c09e8ab3159a04cc0408ca3009a004499d931d15890d160a3815f8246068c43287510abe2afc1558acd1446057c20d834515822b2c39c87370ee21d0c55b809703ca3f742f18ac910da1adc5678f8b0992355a436c089010214123a1c1bb273608aa2afc7430133027404c8305956e37cc511415f90ca1d440af81230346071c0e1887915663c54562855f021e2b3c1828f1c8e8721943a881a310da1e543cb87370ee20d145118df3156e2b340f289130e862b12489c5e31be62adc0d18089010221e45608c51159617944898ac90d461412628c1c9038a2acc78a8e729227131492947438bc6048c56688650f7e057c48986290c8e1d0c567855f1566071c0e48ac115961c2c26483010d0d244e044808704fa005c22c486d864a057c091891310da314456282b904163c74566844d159d3146436887da646288a436c8650ea2057c0918913010e37cc1548ab7159a2ae42268acf10da2af41098c85158a21e45608ded05aa0b3243cc1a3038e070c0e58ab31e2a3144565486582be048c48981a30e661dac3c88345144637cc15582a9156e2afc55c809d03ca178c4328c7d157a21b617d82d71b2521964898123159a0aac55f8df3156e027404382690e860cc495a82d50ec70b3455e47438112020435186ab2705113618093a6868b2b340918913068a2afc1538ab9003e112c7fc8ab708d606ec5628ab30c8e157c567434582be048c0448087013211c49668ac308d62ae456286990c8e38bc567855b0abe2aca0afc12304de057c5118acd08e22b0c239846b068a2b22225c043013611c42358ac915860d162ed8ac4845706ec0dc8ab31a862ad20afc12304de0df40d18df305560aa40af8ab715722acc2af8acf04561d646a18113156a15040e18f311582111c562422b8246157c5678abf157209bc1be89130f761cb41158ac10ec63a0c8118abd07723242115c08907f648aa111c45d1589057e09182a91d8e09bc1be8df3156e0aac55f809d1572244c0d18089038e07041c88399024e04745608ab5034221b443c885f230621f417f8ac5089a112c6a48b1d044608ac0af41238e86048c5118d17023a020402941238e8606ec55b814702461d0c0dd8ab7012e072456581c1156a071c56089130346020404380430e661cec39b87850e5a219413a92af0406082c55e8ab920464d746c88abf099212ec16a8345159e1adc56448658e86244c08e886682471d0c043801f00422ae4561820b04ee09d4380839102463c4a3a1c74310ca2b146318f0690cb2b3468b837d1be62adc4328acf1566244c0d19349256e2afc04e83010d4e04f47e88113065e1cb43ac4f079a2e0df46f98ab710ca2b3c55984c71e0e4adc55f809d06023f446a64f0781023c1a432c86524ad370609f8a2298c72acc6f9889f827a2ada432c081001e013c3a1cab314461d0c6318ab28e8704fc55b81bd158206fc56581b9156a021c432827704ea495c314837d159e350c264830d0eb24e943fb80990e85219655b81bd158206e455a89130112021c505821504262af41e883bb10ca35ec75d889e98c7288c489809702763704567925704162ae400f80430e661d4463181a303860c1478a810e9b83288c09d80971226068c426937f1b82000400f879915720c041838c63157e4e8455e4dc1a49a244c0d1809726fe370468e8ab5061a070c5604fd19a2e04242a080871e122b142a18acb03962b0494584471572082c9a3925721d13c2604480811fe6013a68bc081010e3f42489c087264e3c2468b89129e1309fc9938f091566020408e804b005a244e4898ab89e134eb47849326a75b09fc0438275001e020402793269e133c241388109159a4adc9d4c2a1157d3c2613f8081010e3c22993cacd054a288a92bd257264e2b1220dc1c9039606fc559841b156d4c9e56692ff159a020453b933aa49b051c55b81bb14db04fc559484d898e13242618ac50f6b2b2c9748ac68e87213455f455f84fe1d0c0de81cb156e2b2c2af813b1f66288a3a1c27f03462b0418687431be60aac55b8acd157e))))) (q (q (q (ReplayFast.packedGroup 6 0x32c34080c7156a06bc18384431576350c3a48123096a02346c88acb0f2e1dfc0098ac90eaa02bc55f8a2305160cbc351869b0c5228d45364da38e2a1b8a6c8c4c5158a190c72d4d438246023c04d808d09a22b22340c01302462b3c340808f0136023456484cb158e19b4536cfcb15791a0656780c7156a06bc2218abb060e29b46a1874b1aae34bc3e186810a82156c5628631089e00246e1468188862aec00a86810c62116c5624d69995e288a6a1c0c9018e132426384c315962b145638cdb255929b656786290d03031c55a844315760c1c0098fcb157a0dfc34049df8192031c00a84c9097a131c5658ac9158a336c64f4681835e3eac3bf8d6b0f72355c34083ec8887031c55a80cb01920c1c221837d07262b040d78d43158a277c3228acf14da41442638abd1ad21d2c3dd8df49ad3414455e8123011e026c0468ac9099627c63368ac693bf350c562844307262b040928399018e2ad406581231ad2023c04d808d1592132c26884cf158e16645678acb0e4a15fc38589f113bd35a600982771a862b140638ab508860e4c56081af06fa0c1c6b48acf1b222b2425c874b0f7606bc18380131bea0fa455e83b90d8936460638ab508860df41c98ac11a862b1400982771ad22b3c08c81250246446c2688ab7011a02bc511814720b535a613f81af060e004c09184c70e961eec396932b159235a40468f21016a2adc55f8d931d060b546fa83b905962af26b4cac9035e0c1c2678da7159535363158acc9a87031c55a844307262b040d780c901960e64371812506fa0c1c00a8641273e117c56784b5099a13645648acb01361c2c6d2444381960324009827d08862b1469bc6410c921b8a221c0cb0192004c13e8275018e2ad418384429a2f0ee416944438c8a21f456784c7088609fc6f983af156e2afc56681a5013a1d2c396844c994b119c5644c6388ce314656480af25fd23de155887c90f302bc6e647c195963edc563430791ee1f045678307157a4144186887896f74cac5624a6d86c2031c1c9895c8f831f0426d8913958a13444ad47c191ee0be40098123011a1f041698abd05f62afc9b48a2326f61a6c19f82768f830be4091808d11ee00540068013226e1f04322827d0d3609dc350833f07e64d0455f46458c7e19123e0c015001a44dc1dc88f705f202e400981230196149c06785231566123c55a8ac7122618a43238ac512ba1f047068aca92bb0f547fe83d0922709f435083f31f96440a47bcabb06120c0c5608abd07862aec17c8303157a004c169487987862b02432c30b159e048c2688dc690a3135c7a047d58616150c3188fb48ec712f42638ac91b9e2b121a2c03f016e0d14566475b8276069c05c80011e2a4d946b4474385ce288a31ec4691589185625e830d1aad16b626d81230abf0c549b44007957608145628fc50efe1e0c6978ccf0f8e001c2af8acb0a864d322afcabb158a08147e28d6b098e0c2c0998df3156e0d9c564809b26a2355a003c4c7061618c40998df3156e113c003855f15960d9c564809b26a21d2a2afc1331fca4d32270c3151ae9112e0a78d60875f0aac3274367899e02bc2f68505050e2b140918acd011a0d9c567862b075e2afc6df83371576193c14888f6875f2b341b384cf015e17b428283250d750d9e26780af024602342f685051be62adc9a88287158a0c7c18d8e9f15762af42ef822b0c5e28d42a0855726da2aca143cacd050e10345619393050e105420684b10fa90a1e26c8e1a84bf048c17c830126d22afa117c389201a2572115c287051a2ae46578abe82bf34bc7d541238346048c55d815f1592026c1b38a231be62adc1178acb0392072c0e28ab315823c54184838904561e642708d86845708bc5658367144608ac5628089010204cc02680111c3508be1b38a2302be2b24040822f02660134017938f158508be0af8ac906ce288c6f98ab70bca12ec04d81231576068c1178ab3038e2b041848da2845f057c56484bb06ce288c6f98ab7013608ac56281231576022412f81c315820c241c4822f0c5211742a08d4c84bf048c55d836714460ebc17e8abf195e2ae41028ab502be2b246f98ab70bca12ec1158ac5034602241c18e2705061d643ad8d2f0ff2097c314845d1dda1504563857f0b590ebe78a815f159212ec04d81231576068c1c1879886cf057c56482e788e62b32117c1231576057c564809b03460c241158ac507124e346a2854104fe3c2204dc09b013e0c12115c95b02bf048c55d8acd052208bc1158abf159a057c5118123157602240408caf1572402c1028ac1038e2acc1c1825b04be2dec185862908962b14567801108ba1adc6e88504845f057c5118df3156e048c55d81a301121dfc66787a50f7208bc559813d05ce389c1c18acb156a043408981c3017215042a18ac107362b1418483e908ba327c1f583af0772005c20b870b06d20d9c3218ace845f048c55d81c715820c240e08ab502be288c1158abf195e2ae4102877f0f721dec3bb8acd034602040438151194601341bf87930c2a003c00d83e9157a2144117422b82be288c6f98ab7013a2b340918abb051a068c0448081045614142f1855f026618f456081e50ede1e8c1bf83b48c7b04cc2f18df3156e02740918abb038e070c5598f152601157e040812315760bf4566828d02be288c0438ca3009a) (ReplayFast.packedGroup 6 0x2bc55b804f009a069c13f826d026638b455d41d583aa2afc00a84570a46150422c80c7156602e42a98acb036a0454667813f013218a40638ab3060e4b4455d8d370c8e03345678ab509921d3a140c01508ae4e1404d801508ae15040638ab3060e02e40da84bb1ac907560638ab3017200540ea831106260c3c55d8ac1157a115c22c85410c523ea413cc7571f5507560918dcf26d21d0c56441af818e4e6a08dc4d909a62b2c2bf8ac682231d843dd8e68818f0c1c05c8015018e2ad40ea811102362b3c18a832106362afc5608abd01320eec0d78279158a36445658851158e3edc2608d3e84f3075408d8acf062a2afc18f8abb05120c84560831b157a39340ea811b159e031c55a832115820c6c55e83bb062a2afc04c811101160c1c05c80150ef635ac3ae85811aad06be0ea811b159e0c7c55d831b157a082418a8abf01320c84560808b018e2ad406580c9060e18a43218ac5159a0a34505878104b9046e0ea811b157e0c4c187831115822af455d81af0ef609e4314837f1f5509e60d7877b03aa046c55f831115760c4c560830f157a09e4562837f1ad909e60ea808b1bd506be0638ab503aa046c55f831315820c3c55e83bb0222022c05c80150eba05a433683ec8237075404580cb01920054009811b157606bc56282811a6e117c0928278850306bc562811b15760754045801504da11620d7c1af14460a7c04c8111060e131c3a5872d0132113456641af818e2ad40ea811b15760c745608317157a0eec06483d10106003472780990f0e2ae415488e882370754041800d023609fc14588b28237026408881d501160c1c00a81af1596132408d8a2303622b1471d8099154e2af418c8ffb158106c604c863105022ae499593331591046e08883071aae1f0c3a58d2f0246046c56286311f8a3514004800306fa113c68e8541026604ba08dc1d50116048c08d855b1c71046e00a811b08ad06be00a81af097a131c5648681158906be04c8111035e2b0408881d5011600547118ac50c623fea0d7c09919a22b32088c1d50116020c0638ab5024606c40d281af15962adc5608cbd1be62b3c5118111158a11a42258ac88223048c0888acc83ab031c55a801503aa232c56283850362388c565438582460754046841b156e3c844478acf1bb62afc25e8797011e0e1456084431576240c176441b911e2b3c4ef841a8d03159464f441b818e2ad40d289030d022b1c3cb812303aa0234047844315760c1c05c801500261d243af8aa708362af2481c8cb158a075400a8e3a91971a04563888f159e1e5c09181d5011a023c1c28ac108862aec0638ab501960c1c00a8631098e256c55b81a512063692340c88f159e1e5c09181d5011a023c1c28ac108862aec0638ab5060e02e400984c311962b14318895b156e06943a48903154e1d7c56586811579232e0ea801508ae232c384888f159e130c09181d5011a023c0638ab501920c1c2a08cdb159606c42bf87490fea16d2465c88f159e130c09181d5011a023c1c28ac1018e2ad406483070172329456288cb024a336c2038acb077206c469f8fb691973294562888f159e130c23c879702460754046808f070a2b042218abb018e2ad406583070172005422f862911964dc45654ca5911e2b3c2218abb0c62369a447c88f0246075404683851582032c064801524561a743148643158a2b346d38ac7091213ec6524da78f2e048c0ea808d011e0e1456084431576031c55a8307017212fc4658acb1206069455b895ba67a3c82481cd4506fa4c92465c1b11a8a1d241be875f080e0ee47db488f8f2e048c0ea808d011e0e1456084431576031c55a80cb060e02e400a80130e362b2c0d88da5158e13043a4874b0ebe34bc7db83b905a62af47088dc88f2f07542218abb07170e2c56641d588862aec53681d50f2e2af44478ac509a6136c563866d159d223e4ad81d50f2e2af425a8085070a2b042218abb018e2ad418384cd1bde133c5628acf159618c40d88aa683ab110c55d80c70196048c04d8d431592133c265859914da0754511809708962ada0eacab501362b242658ac7099e2b2c2bf84cd159e37cc0d0864f1be62adc04e8abf1576026c56484cd158a18c4465890303aa0ab44478007157129b69988abf051e4c845114797818e2ad43cb81b1034a2b2c55b84d9099e4d145624797801a1e5c26984cb158a2b240428469144605440264797818e2ad418384b50e921d7c0428385158202e40068013158e0b4c1dc8fb7159613642678ac5159211a4511932502320132340cd171f6d0e160638ab50172004c34087970ebe0e1426e84d71b4e2b2a1c2c7970ebe1a046a180c7156a110c55d80cb0192004c1c286290c862b14566838b14da282e0d78307017200541dd8aa70b0305a425f83ed8afa123c563438b82460a341498abf26d2288a1c2c7970ebe031c55a81af017200540098daf070a2b1c7e58cc3157a15f498f43858d0236bc0638ab5035e110c55d80c901961e5c3dc875f0172004c5058fcb0d422af4384871507760fb4371816907160e142fb85809b5f031c55a801501961e5c3af80b900262b2c6d28da7958e3edc1dd8a6c9b4b164c247485190a24e7a6c8c565273d1e5e3408d43018e2ad40d780cb01920c1c00a87491b222b2c3cb84b9096e2b1456385650c864ab23cbc0150192)) (q (ReplayFast.packedGroup 6 0xdf4009811115760c7413e8629018e2acc0da810f158a150c18380b91a8e1d3499587c7159220ec563813d01662ada0b4c1111576059c18e80c7156606d40878ac50a860c1c05c8d65021e2b146a1816882cf044455d810f158a048c56081af02ce023c04d809915922afc270831102d32b3c6a6830482cf2b040878ac50172031c55981af036a150c1838d64822315fc0888abf021e2b140b38acf0c6205a40638ab3036a150c18380b9060a35920b4c10f158a031c55980b9061e0c4c55e8ac1071209e4709416782222afc0638ab3036a043c562854300122ad418380b902460c546a18d471aca059c099837d07122adc56080b107fa05bc0fb416782222afc18a8d43018e2acc0da810f158a150c18380b9023504460638ab3036a043c5628543060e02e404c8111144637cc55b811b827a351a088c099018e2acc18381b51bc9010674792ab089d00260878ac5018e2acc18381ad02362aec2c08abf0362026431480411596150c26292270e9a04cc3e3844f001210246d88ac304fe0a2c7e18a228083059c5608581157e04440918385011a0104567811b1576031c0878ac515661c6c0b484b9259e3c845118ab719a6209a0b4c041159e059c560871b0b022afc088812301320e1404680c7156606b40ae83070172005400687450eba07541be8407077244dc0b480d10afa148c8dc41d58b022afc04c81d482cf160455f811b1576031c559838902cd16060208acf02362aec0638ab3035a0c1c09183151a860e149b48de514450e160208acf021e244a0d8c0c71566046c55d8383157e044408d8abb021e2b140638ab30246059c56081b1096a12e4967808d1e42288c4138ab683632afc0b38ac10132010456780c7156606b40878ac5060e02e40918d650a82150c565869f26b21b020b3c1110132046c55d801303620e140b38d17157906c60878ac5018e2acc09184b50972023456480af1e42288c7ec8ab6822302640208acf02362aec0638ab3035a043c56280b9002a022c190831b15822af41c483bb022216041c2404182362aec0638ab3035a043c56283070c62131c3a4874f157e02640d8804114460e243408ac08e9f1d24045810f158a046c55d8631018e2acc0d680b902460c3c1898abd158208249c483bb07121f542a08d6d00822b2c3bd809b0eba2b247f781688e93043c562811b157618c40638ab30e920e0c1824749818e2acc08d8abb070601060878ac5098e031c55981ad060e1d2c697811b157618c405c87991a8a098c9988205157e2ae40208d68860b043c56280c7156602e4091808f0136023456484cf09962b2c3e28ac68237043c56280c7156602e4009812302360c14047809b01322b2455f83111b7e13843aa827d09962b3c565837d158e2b3431587c4860b0c140638ab30e920c5c18e8311157a2b0455f838107091d260638ab3035a0c1c0ae811b060a1d24667810f158a02e4009812304fa0df41b0932b1aca384c0688ac90a822b2c29384cf0d4b17b42ec4305821e2b1409184b5098e131425c8acf15962b2418f911b0eaa02340578345144507560638ab3035a0c1c05c87990e4e04f4182411b82ba031c087811b0d4a2b240ea831d021e2b1409184d105030a0456646a5821e2dea0eac1d51599059e0878ac5018e2acc0d680b9060e35942a18acb0f3204cc3a2875d163a059c55b81871bcd0e160878ac5018e2acc0d680b9060e35942a18acb0f3204cc3a2875d1c820eec0c38b1d1bce2ada0eacac102ba043c56280c70246046c18f81d5096a12e4140cc5101190756063810f02ba046c18f8d43156606b456283070172048c3a48ccf035e384c56584dd18c6023208dced7165e192c36e80d0821f075408781af1581043e0638ab3021e0e143a78abb0eae2ad40d683070f021d2c3fb87450eba2b343238acf050209b432486410c5207541be80b9002a003400981230d4a1d7c1dc913720fa34dc29381690d0e046c66b87090bc21f023c0c281070a1d3c55d826d0246023c04d808d0ec31334564475f880e1c2438e868709b21ef4046808f0e991d5e06680cf1a6d15fe063838315650a060ea80c7156615fc140468186260c6455f8abd01320a2c553457f8afe288c087838503aa0df40638ab30026191c6c292af04ea2b3c5668abf157a0c74353809905462b040d98f4b0e5a4ad22bfc1d5018e2acc98880c7156637cc55b81a7021e0e14091857f04fe1a0443c8ac90e9e2aec32382ab159e347c55f474f818e2acc1c181d48d0318a4041831304da0c6455f8abb157a02649c5457f83aa0df40638ab3001a004c027808304ea0a02087c1d5018e2acc988810f144612d400a81230afe02341909387159e327c9b9457f815e0a1c56484bb1595043e0638ab30afe04fc087457f896a07541be8013024615fc0418acd05460a4c55f8dbf157515fe13f82751576117e1498acc821f01dc03d84b5070a18a40638ab3060e02e400a84570a82043c66792491576112e3238443909a2b3a20dcac11e2e2af21f6c0c71566048c1f64385802a0e1422c43ed9c7e02d45608dbf07122aea1c2c1d506fa031c5598013011609f4140c383157507560ea84d91596031c55984b5036a1334564809b01720c1c3cc8133010a00340268dc083ab031c5598307002a0034091845708b215043148281159207545118df310f2) (ReplayFast.packedGroup 6 0x2b2413f8acd1be62adc35383012676328c0998367159606ac0fc92d3036107560b38ac9158a2b342f181d50266328c99d4263815e2b34091862f0c562aec567831f1ae9075656281d51566059c564827f04c613141b38aca84c737cc55b826315820bfc0578099159a4d843c881f9089a1a8c8918ace84c702bc04c8acd1be62adc0918def159e18ac3538301098e07e43c887bf0ffe1a1c0d581a50e122b2c55a84cf1fee3c5c563822f8cda2af20eac09903aa2b0411782a9088e2ae2117cac11be62adc0d3827f159a2aec3178ffb088a08ba0eacdf3156e069c0b38ac901320c9413f8acd03aa2aec15888650c5e0e0c99993571a89075609180af04fe37cc55b831d0e8e023456584d11f662b3a0b3c27f1be62adc0ea8abb02ce2acc0d3813d16f62b3435580991be62adc13181e50ede1dcc6a5872d256a20fc198844d157a2b0416a8acf0426321467293351569098e6f98ab70bca0a1c5654167959a05440b381dc84c3347c56741d5959a002409181d51566119c7e48ac483f3026419741d5959a07540eec467158907566f98ab7034e0bf456686ab013209fc6d984b709761ed20d8c09903c906be6f9937d156d05be26b855e82cf0024091815f8ab604aa08dc123021e36fa088c3b91d0500fe55e8abf02ce2b0408d8abf02ce2b040a39381039e0df404c803f0012048c69c811110ea0eec55a817d030e07740af876e82cf0bec0a3938106fa02640048393072a0e34559872726a612d41be81230e661ce43a88771021a044c0f2875b0a82178c2d083f30bbe2b2a08acabf04ce09ac14f814706fa045456082ff02360b2c16a89191b25057e3d183b48237051c9c0837d013200241dc835d1d061edc3dd87371aa24d4c1cc8ab2822b0a7c0a3938106fa02641c99201156504462c5815a821f2b3405a80b2812f176c561407d94464eac5118099157e0c4455d8293062a2b3c316830f157a28d43bf87f50f720c4c5608097156e043c0a78009024604ac09485410aca0df4565870b1b7220f46f183b90afa01f2087cab301322afc1888abb05260c54567862d06262b0404d8ac900e604fc117854108e23ffc561410b82161194562410b862209d41c98123159a4adc51180c79b9e02ce2398ac880fb061455a4077816a1382025c12300960c543aa404b956e288c55f8041096a048c046804b068a2aea025c07700f601f46f24041863e0c8455d8fd91581002600a810f158a002455a8041096a131425f81b1159501060048ab5018e2acc18380b9024602cc5658167022a010456784dd011a012c5648f211bba02bc55b8abf144604ec7f5404b822a02cc565811102ce031c55983070172042c55b81a7023501060598acb022a04440b38009156a043c56280c715660c1c05c800d02be2afc6ee8ac9008209fc0b78ab7034e11a451180ad009604cc6a3416f822a02cc5658009156a057c55f8ddd1592042e087933d1589010608a80b31596002455a815f157e3774564810f158a042c55d86310222059c0638ab3060e01040d3933d156d057e0878ac502162aec31880b3159604540888167018e2acc18393310082069c0ea8ab6822b059c0858abb021e2b140638ab3060e05bc08a81af159e18c49c68ac106260c6455f8abd26624cac51a8ac90f061f1c205931b158e328456141158116059c0858abb01662b2c0878ac5018e2acc05c8073013602645648abf07da0c541878115159e2af43ac863102bd06be0b3810b1576031c5598307017207e20b7c16702162aec0638ab3060e02e40b781af159e07e61908ac1036636ea0d7c16f00122ad40598acb0b1e2b1c0b3810b1576043c56280c715660c1c318938d158219b418c8abc82df02cc5658099157e0c54187816e82cf02cc56581230a82059c04d809902222b2455f808b0bda0c5418785d902df2b3c0d78abc82cf043c56280c7156615040598acb00122ad40b381a7156e05bc0eac837268905be2f78083011632e40b8904e82cf031c559810b15760e0c0b38ac1018e2acc2a080b315960c1c05c81d5159e05bc44f879882cf043c56280c71566042c55d80b315960e240b381d5159e13749a5830702162aec1c58d4483ab059c0858abb01662b2c0048ab5021e2b140638ab3060e02e43188d570f3235146b581332662098c55f82051bba2ae4564846919b2288a0b4c4d502d106c656381698b1e123a0b3c167157e020c0858abb018e2acc18380b9001a355c3cc8d6b026605a4567831b157a372413f828b0096288a0b4c10f158a0c1c318933104c1059e0858abb021e2b141838315061e2b3c55e86311a523eaa085c0b31596059c18b8abd063e2b3c1838311157e02640638ab3063a2b040d981af0ffe1dac3a587bb011602e40918169156e046c0d985410bb217842f1870903ca042c1f541af80122ad40d6c58f13e105a60b38317157a0c7c56780b31596002455a81ad0a8217bc0b489f0835b37cc511816706222afc04c80c715660c7456081b3063e022c04180b31596002455a810f158a0c1c05c81231a8e04cc0fc85ef08d205c45648e75194d059e0878ac52656059a0b7c4dd0e363d1a0b4c4d525f9059e0598acb021e2b140918ac9099e0a02088c123011e026c04684cf159102ce0878ac50026044455d8167063a05a41be82750166026447b8abe8167002455a816702d2))) (q (q (ReplayFast.packedGroup 6 0x46e04b8ac9008202cc562805301362aec17e800714460a2c04c8aa70c5211bc561840d1cb6098204bc04101662b14029809b15760bf40038a230516026409184cd02362b34046831b157a057c553862908e2025a0afc11b01662b142668123011a0c840af411b82362b1c56780b3158a133409181ad02be3c5c11741ad81662b14266804100a6026c55d82fd000e288c1458099024606b455381a5083506b6029809b15760bf404c8007144601040598ac50516048c31485db18da2b0c010855b1a3a2acc099813b1ac22ada0d2c04100a6026c55d82fd000e288c14580990012048c6d88d4500060df41c48d1d034a2aca0afcac1099a048c0d981b703522acc5658ab71c56159465985f11a16177a08dc0b3158a3bb4314809b01662b14029811b1582010455d82fd013233142a0938d0ab62aca08dc0b3158a1054266804100a6026c55d809902463c5c55e8c9f1dda18a49c5855b25d22acc0da8aca8083046c55984b501662b1402980071446048c4268acf02be2b2c25d84c115922b1c6a78eed00821a346f48ab682bf2134567811b156602cc56280530132001c70e855315864e3c564804b1f763cc208dc0b3158a0024091815f01662b1400481230b16156c09840c7829e04aa04dc0c701362b22088cf011595031e0638317157a0c7c567800714462b343368ac722524e8a063c0c701662b12063c09b1592048c6e640b3800e21f204dc0070e85014e55f8053159901f6251850280ef378455b4053800e288c091805300fa2aec08d809b158a18ac56780770165026e0038a2305ce1d8203ec053024618b43178acf158a0c547004053800e288c1528053159e001c0918111018e2aec327809b1b8a023455e807d062628d45608d6b000e288c2388ac31c3a213479f8aca818f001c51180c7275506960998128818f001c51183110246031a0b3cd0904ed04460038a2301364eac00393911445026e0038a230246022c23580c71589014e0038a23024601dc18a8ac9011a136c31e400780a62b140038acd0222026c564411180a62dea03ad3791581014e0888acd00a62b3c03a80af1592136c0b3845882232b340298acf0b5a2afc03a80af15920024314864715760bf414681110f2a35ac12e8203040a2ae4016801902cf10349ca411180a62b3c2d68abf159a191c55d828d05fa01d40578ac90d5607e203ac053159e16b455f84db000e2b346f98ab70246023417c831f06360c8455d8abd15820a3410480750c5209746b5879520464e6203acdf3156e014c5678321158206a418d8abd0b5a2afc566831f15760a3417c8099000e01d456486ab107e1e543c88d6b0ffe372425b84bb07122b1c5658ab3082a3642029cacd00a618ac562862d157618a4003811101064d2413b4111959a001c02986290c562b143168abb009e3c2c90a4075815e4e5a029c07515922b340298ac5000e026e654933a80eb2dec029c007159a014c04284cd159229dc9ca4053959a014c9d48053159a048c0568dbf04562aea029c12300ea2aec0298abf015a36fa029c00700ea2aec9a48df3156e026c5658167158206a40298ac9097a0442029c007015e014c099836682cf001c6f98ab7063a1d1c13a8ac9270212f468f409b959a1a9c12f8df3156e048c26481ab01362b0418e808d015e044668f8ac881371324385883f0d0e1efc3c84075959a097c6f98ab700ea2b2c0d581671582026c55f80990d4e044441f409b80ea2b2c0b38ac10e1637cc55b81ab0992097c09180ad1b8a2af451a8aa70efe1e0c04d87f50f7a2b2434386a30cda141456385e30b664d520b3c4c9159a37cc55b8123265e2afc189936880eb37cc55b8075035206945608397156901d6566825f00ea2afc04c86a703f2044600487950f2235ac746825d1f8e2b1c1018ab9082a00b400c407584be048c0568dc526d22af41898ac106fe28d43bf87b90012048c69283e9156a0ee40d68184800f2b34091827f02222afc15680ad05562ae455d816700ea01cc04d8ac900ee2b3c3168fc70efe1ee400384cd1b9e0c4c19b850515820dfc1f5870b0bda2b2a003c27f02222afc1568ab905562aec0918acd02ce026c5648077159e18b47e3877f0f7201cc03a80ad075e001c6e29369157a0c4c1998ac106fe0fa41dc897a800f2b1413f8111157e0ab455c82ab1576048c566816701362b2403b8acf0c5a3f1c3c187c70012132c2678ac71596102c41d85411566001c095416782222afc1558abb159a059c432830b15922b3c2d681dc82cf2b340918111157e059c56780770b5a07745644167959a048c0888abf02ce4da425a82ab15760ab455c827f1be62adc3168fc71ad64df46ab416782222afc1558abb04fe2b346f98ab705f20c54189830f159e2b0455e862d03522134553411184fe2b34091809902ce2b2405781b1099a023417c8111159e06bc143844d15961cb4264874a8223059c56480af024606c4266808d064a0c7c1588df3156e059c56480af024606c4266808d06422b040d4831f15760c6c55e820905f209fc0048b4702660dfc3c9825b10962ad43bf81870f7204440be41b182ce2b24057809904fe37cc55b800902462b1413181d503622b3c268808d063e0c6c1908abb157a2b041048a3503523f3c3bf84bf098a1dc45638acb03c6061c7f68793156906c60ea8ac502ce) (ReplayFast.packedGroup 6 0xb9e160914085af188c96a42cb818a4252161c6710f5e0ef2149c35524ca46b2146d2dd1b5909261248624851700c486842879cc6116a140c5270a4a327213cc9dd13f9098e1488a5e84c3405412d8a0084bf297c147828314cd09762de922084b7183c80a91be845f055c825422b802600341284051805a0142111c41d0919082628b851b1331081e19b92f4840b04741ae90848407109c30b41f9886214fa0f1c35501e20dea0eec6cb1d81075630484530c9506ce1aa8d0483630d540d7c603246a2b9a0d6c40f091d069e2738f5a834b0364760415f802a004407e4123863e437208dc4d51e6500260048b0715f20b5c5804115822a2cac0a28a4e822b04e409f8a42822314fc2bb410f8db21b841cf410b889218e2059c6e91d2902865068eba813711f45f78f6281330c0c553407b86a208b497682c1206e06341b840798396177a03bc01918fe46aa03ac4ab00a712c4025c0a900d1010e36f86d70739010633c85fd0f1100fe1208ae680430c8479c401b90e222041f288748013002460482db17b1002616e82d917a9001e0e19254800b0c5435b8346800715442ae8d088003000c0038a2300ea2afc00093748007001c993400180020bfc56082fb157a0c0456782fd157601e40298ab30082023c0428007144600243238c85071a0e548c1813f0a824d4c9bb87328003014c5598041011e001c511800300f6001400080991e41001604d8abf000e288c14580051575000600180070136010405b801b158e2adc0258ac500a62acc51180211576000439987511a82331477685410c524dac418401b80a62acc00384c30982006a000cab700422aec0298ab3000e288c09d809b008202dc55f803f0006012c562808f008601dc0008ac30bb63ffc314854125a2333c4184021807e000c0258ac500422ae41058f1d088500860298ab3000e288c09d809b157e00fc020808f0106048c96687330e761e1439680a1157a408c0108ac081431cec396809b157e00fc001804b158a01040478c85159e2b34353832d05aa3ff2002c09b157e000c0038a23000a4ca204dc00300f6014c5598041011e001c51180b51592026604d936e807f000c03d80531566010404780850106001c511837d007e2aec04c80b1156e04ec1c58d348133000c1be803f1576026425d8acb09be012c5628041000e02dc2a9935a8133014c5598041000e288c5648f21016a2adc4138abe807f0df40258ac500f6014c5598041011e001c51180991572026c5648f21016a2adc55f813b052a4b340508d51007e1ccc78a872d0ea2044c2a08acd01664c4c56740b38082026c56480b5157e3c8455b804b158a1a9c264883f15960f3c560409b80962b1425d84bd15962b3c3238f008133012c5628041000a0264153826f01362adc79084bb0221026e0038a23022a00fa04cc0410106012c562820b089609da025c0531566010400384b9098e13145648f2100372b3c0258aca800b082c0208083000e288c13f8277000a2afc1518acc800b01040418123016a1d8c5648acf0972191c5624003800e288c004800500062aec00d827f01320e341ca829f05322afc55c820b012e042c561409984fe001c5118d1921d5006e0298ab3000e288c09f80990035008610382c28037000c55d8041011e001c5118d1d0036008400f815f1585000e0038a2300a62acc09f8003013301040298ab3034e2adc79081b51596001c511846f15864cf470e8ac48007026455f8a6d00a62acc020808f010a001c5118d571a3a31a46b580030a8209742248629044502660298ab30082023c0038a2301622adc0d38de4800b014c5598041011e001c5118ac10366001455f80b1156e04ec04c8abb08be194a04cc0531566001c5118041000a2afc0588ab70132360c55c8841000e288c6c190ea800b02640038a23000a0a5414580b31572082c55d40058082023c0038a2300a62acc56081b31aae35ac6a587ff0ed61ccc04c808500ee2b0c08d8abb07123514087809b0c5200142348fa9158a1504707411b8132014c5598ac10366001c5118041011e1ffc39980771586046c00d801f02bf2ae410580071446002400c840d26e9046e0298ab3158206cc0038a230082023c3954077800e288c0108076821f0e2412d40b38082020c0038a2304fe0a2c13a8aba80ef0104047800714460024091846f00863c8403b409981322b02050c10d1a664b3204dc053156606cc020808f000e288c004812315923c8405a8ab7157e214c58e8ab526ce2b5204cc053156606cc0038a2306fa01d43938abe812f082c78940758082001c0878a2280a7014c0038a2326ea00240918041010a001c51180c71c5e01d49b180b680eb0024091812b026604c4020808f010a001c51180b50ef22afc64f8c6d1b8e0bfc304870100ea2aea020c009024602cc5628041012e136456581ab036a2adc5598099018d025e04c8097159202cc56280071b3a288a04cc04101662b140298ab3036a4e12029c0b30ab62b12020c0971592001c511884501662b14206811b157a025c56480b3158a014c091804108b23c5c046845715820c6c0504041808202cc56280071446014c04d8abb051602640af845b0c5206941768ac082bf014c04d8abb05fa02640038a23008202cc562828b012e2b2426d8acf0d52357c16a808b02362af42a7855925b5)) (q (ReplayFast.packedGroup 6 0x1e56120833b0c4e1aec25cc9eb0d8212a425c470b837a0bf230ac403062642ba288ce8105ed041600a80110209143e36f86dd024a0342269c1630a1a1ec496140d78ada035a1f3c10f063a1cb2110d1f104410eee7888e06865708d411f801883cb027419592d303c90d2666e8b2284431c0c696931483bb02447ae40d78ad2009c06b41a58a1a069206bc3d907ba41844d489a1008a2562013c3dd07aa009c9308e770b6e147c1ec856d226225dc3818ed11f1a1f0c1378794808b011497b80d901ae2512022c88b10c203744374027808a009c38183d90f75011601387030dd60f541ee883107b20b5483089bd008a35742cd8ef102ba210c3d4883524da32da022c3d516cd009e01383d507ba20c44de40278a3e01142c983dd07b2009c2cd89af117a24fc37488210ff615ac683887e804f147c2c9859b07ba0f6416a8cb720c220cc3eb8ceb104221543fd89af117a24fc98b89a10bd2179c68381d91d82117c0ee853503a214442878d5d0e1a009c1f283e70c2a4a9c69e87a304420ed2066c0d1200101161ee83d5106226f41ea83dd008a17345238e7702ba0f6416a8cb7127e1ba442187a91aee49b44af83e1073d011628f84d307ba0f5473b8f8d0b22159c20a8479106e1f0c36f83bb008a0ecc4d9404587ba0f5473b8a4703860e6c137804507b226bc1ea83dd106226f433b851f0e76057416a834d148e03348f88783010e0204033870b09be1ae4259834924ee0bda385d0611042210c3fd87a90bce1c2c1df8cb68f2b1e541cd48378a3e42dc2c844d38a3e16441ee83d51cee159c26990b6906b24cc4a989350fff387c6bb44d387ba0f5473b8f8d0a3e134c0bb85910ace105441b87ff07b2426c41a89b31072212440387db08151ffe28f859107ba0f5473b8567082a134c0bb8f8d106e11e41ec87ff23960cec35d8677076624ea3ffc51f0ffe164241bc8bf0c0627ac93b86208fff11e41ea83dd10620f644de91cb137600fc33d83b30f0e1b0a269c51f0b220f741ea8e770ace134c23c883107b2291c37185f71f1a180c32187ff213626f44dd867b1f4120d61ec87bb134120c62e5901d0df61c843e387be8bd72fe43fd86e70842139485f85eb031e3e0a414cb4b24c62d82413ca4719da05f2411cdf11f864acc25947ff866a1aea3fbc9f921b627f23facd3707491f5627b86c08f8f147c2e58e03203a1e5c2c884d71cee3c7c76847c58a3e413c0fe85cd0b251f0e69b83a08f831c843dfc1c305f901161ec80450f7715ac898404587b215ac4bb83d507b20f743af8e7b0f7e1c0c28f87890f8209ac1378f8d0b9617343dd87b9011a47c4022910505711f062b587030a3e0e841b092c1208a07e4882802b05691efe381851f06be34243c483a08f7b4af496047bb87420e7c941844e8f730ccc19c808c8f6f3e8c2c847b58a6a1f7422f47af8fba0dc23cbc51f0b96407437d872121561e560e18a468f271e247c64791a4c216dc93a85f48f13155c73b8ef08f0f25e44da47858ba63c8a064c0c927391e0e36f86db0dc23d3482886c50c991e0606681828a8b144c2d385448eff168c873477b87ca33e23bcd1bb0dee25d23b9c5130fda3d8a3b8cea713511dae4ee89f48ec7039c07980188caf046483744c78dda131a25bc657096d1d862338a9c8ebf120c986474780261d1a0dfc0b5037d0bee1c982fa83ab1bfc0ea4005816a0012063c1bb018d1d760a48cd48eb7084478247578dfe4a52141c28320151d5638491c88ea31bec97c41c18382348a254c0a909511d3e1aa91788e9b33748eb474b8dce3db23a4c36124191d1e00692248e8b1ba441147438ba222b239dc35f21f91cde20684170a7d1cce01b8cfa894f00d420784a7087501f6265807c8e5b1b64813472b8dae1b7c143432d9f360cb46854727878a3632200c5e70802160a354c11902b51a7e8cd8c788d0f168c42d4681885e155431086dd0c0e14fc75590a68ce3210c3d492c28c5b168c31646538b9e397231ec15d0b2d18e6138821c8c5f1b9c760462d87ca3572315c26b04de1a6a2f8c39d073e1796846895c8b67058c8b741a58dce06922d6c1f10be9162e37286590bf2332c6004581a1ea13dc0f681f51d3e1c7439186bf0dfa0c4c2c083fc8b0b00d46ff4581a1ea13dc1ea838715c212bc01a80a51f7115fe28d815f235515960538b848abf17e432c86328abb018c5c245598a32441470a4553886e10f401a84ae8a5b19ec33f8a0489c3281c33c8a0889b3024451c41bf89a206fa263c5fd0cfe18d2260c05719160b9225dc6fd073a4b9c1d044b9a6be0bda25bc5f9210e4a1c6de44b590521ab2246d2f10d810d161a28ad115a5096632f825888bf0d441b8444f873e0e8418e8166889b0c7413e444b88fa3e7c337444786aa48d2221cd0923d910761a988348837172c7c7440b884a14b2204c425217d101e021864c84c706841eb925c84bf098c12f43ed8aae4afa1f5c33b0d750f3e2ce8daa8777419c92843af8df217141cbc6930e390e2e42a87ab0fd616141df41ad89aa06b21c4c17d030607142c843859536125454c436795ae2e0a1a2c05515a22d9416e8b708663398c22b432f801e004c07f432d863a391218bc08311710c2e01c8e34860f0b7416c8bd0860b00d471a43038df21c8217ece050e410bee0e3831d07f90bb604e83bb0f0d) (q (ReplayFast.packedGroup 6 0x2b2e85287ac8e4b324c6938724800f0bf400387209593071c2b34ac7856a38f41584ac5856a0ac40178e3c84131b741044ac385624da415a47cd8dba1b843e64ac1814e01ba55fc819101d2af61f98e549577491c1cf4ab986ba0fcc7614ab78b764a9474385948f271bec3c9433d867a28f255ac6fd0e420fec7514ab38a3e395412e83ba955b0d4c2fd82c105852a9e7368594954b0b04826455d89ee171c19a86bf0aba3a7a54ec3e124d90c6616986c506321c7a54dc163167e3af49614a7b9d36470a536c5530955299e37e8fc11c7e1c722c1cff119e6160a52fc01323152976053834694af3b942c84a4f83ea325251ec5bb0e3928e62bb86fb1de2474c7c64a35816a36fa517c0bf025528b6905812a870b0e145174a2388ca2fd2506c5fd17d5282e528814716c121c64388b6316d127d609f813d14b9080e285862e83cf16742d941e181b2080a039c1e700e607824f8c4250bf241ac821861693bf1b8429f46118c2222a24cac13d14ad0e061c0837f16dd216e42d8bf092331094285874a8d5b19e4356491382c63ae2481c9030cc2199c4ff49039212196448547618ec22ab462b8c6491ef1384624485397d20a3c53f47c98dbe1b6c37086511f7a2cba3b0d0130ec22a923b6c42f1fc11d0623c90b28e7b1124635473382f60f7a29dc0c30a761cca355c6070416188a320c3fb213d06260c48a7a8553198c4c74189945a063c0c48ade84eb1e3c16f4253a65a0682067cae70879008e016820b0552013c13a8083010a4d1c0118641019e10348f885dd08ad008e105802d055209d40278083268e240c31f8023005a013c1aa8701126a1b8c63f80af010a37dc0678f9d1cc1033e01680bd8c423f5205dd26901ba1eba011c02d04160aa413a804f01064d1c481863f04a62464047824f07aa008a047c42d2431008e10582a91bee32bc016804f015e020c9a38903049e094c48c87c904ea0144380863f13be0b541be87bb017a008c0478b1f17161cf45e0408f85aa0df40478a0b11ed023e5058ba8804700b412782d500a204cc1be804f011e02040418caf0f7637dc06786ab16c22eec57a80bb00461db402e87411a963f947d88bc31c122ed23b6c491092a31345df40cf805a093c16a825300a204cc1be804f011e32bc3dd8df7019e1aae23386ab12262dca067c37d019e178c27584e50ae217748f8842b1329033e06780bb2571033e56e818f0eda3a1205ec20b055237dc016804f01064d1c481891904ea0144380863f13be0df404787bb019e05744f889f502ae15c442985e316962cb405e92b893eb00b402780af011e1eec028815713e9282e15088fa93eb04cc5958b490ae202f42f18d8693e3082c154802d004e093a429c1a108ce289c45e40cf84160aa4016804f015e020c9a38903123209d4380863f13ea372c78986e310a6033c4f849f5805a013c057824f010247c41ee8a47020a27c659b8b3b08ce2ce24efc391024224d46714903841600b41548275009e020c481934692272e9c5818157122526d646c88cd0b4e23224bdc1631b011b0e33d86c292f31b9437389d492eb31fc29f45dda2e617724adc18101a124ee1aa839e926b1b8c292c5270a4a006248cc02d04a6180c95840cd8dba03321b3cad706ce2b6424c8b8892271cf45a648f98e3e1782355c6ab054223e2481c20b2022375c1ec825291ef2dd439e8b0485330a647fc48e5978a2eec3188ba2919714ec65d48b989fa1afa459c081010616ec7328722915b099c157489f827e04e451e488f964a051452448819b520f4243ecc911a4e0e7243cc52701a10f360e183cd148d21d61c38ea690e30e0c5e4486f98ba304c3368c5290cb06ac0da8b6084eb013c041827490b70e0c5bf485380564b92428c1770b9a3bc2426c0e3034114b638f90e10e41141605a850489c314b4270484b89ee1b0425780a71081080e21388a50405211636d86df0c9921062578ff509551f2657382ef0d8111d666f87c908e920fe32c85f9180120d637e85bb0e411f3619886548f03144c2ce8df88abf196422486f31002202440687cd0abe43c463a471184ce0ad22c3c3611bb10efe376859f0e21035e3c0850e804f035c4d783bf004e26a21dfc83f13760efc2c384b9867612e435d4587906a26842c388fb075a15ac43f43bf93660efc4db883f13760f7441a88bd05aa32dc0b189a10cb20efc4db85f90a2e161c16a8cb706a21ba44248839106626c43b3880713260aec30b821f0452107c47d853f0676034c17b8055032520fe1df89b70b0e1ba432e883d89d620ee33c8f5a906b161c1ee83d9106920de212874a906b14ac374931712b11f763ee8f608ecb075c3b247c38dca23922c3c3d9127d12e61ee8241097242221dfc3d9127e035c1ee80270fea1bfc1ec82d5196e26a41a881630b0e4c5c4d087c3077e0f8441a8eb122a920d62cd91d10e4226f22c3c2d5196e1fd401389a902c6035c4d78587137a0b5465b86e91362212442187f118c219b4759458785aa32dc3fa80271352058c1a880d7135e1ba437f884910861fc43d483bf07c2342c390871f23b2427c4dd859b0ba619dc046858708f211f44cb8063096210bc27589b30cc63d6a3fac3dd11791f0e3d687d71ec11eee0558e368f03060c06780150e061e040c0908d011207148ea81c30fea11623d8c45923a9) (ReplayFast.packedGroup 6 0x47c26f1cf0f1bc3400490d4ddda2262adc2c886d90309376e18f871e9b9f3f7c76280e701e63aa26e6c2451dc63b524efc9df06f51dfe3fe877e972b03d45ca4dc7866a1afa6b2c6031ac9370e1ad83590c4a2cce2158b329b83245c35f4dbf879a1b8a6decc7910963e1c3ea84d7122e123c0f685bd21e936ee2dd8f989b734a4c1228db38dbe188a5cac42f135a36145ca853e8acb159465f4db198f2327445f4daf8a3246d48034da98c062f1a6d3c42d23fd03de661838681d303dc0748ea89b3b229c27b89a710961f547c38c79116e0cfc26b8019011a21442474c5198a203fa6c9cdb71a96134424b91f69b2313ac3564d8d9dda39e2249c5d509250c46188827c837704bc95f81bb0be90b1e63f82c71f99361e0dc8916935b3b146718fde90f721ec4d647858f0a3c7a69ec6811a79101e188840696770fc459d455d8b7615722a2c6ef0a890f3636d83cc919713dc25944118822232a14cc01f05311e1637d87848e8f00543a34c798c0a31e2064c38f0191361628d91aa8e9f1b743a7428d8a3e0a32633c355245d28363798a0c98b300c48504aaf98b2319c2328aae952730ec549846518652fae5ea84890112041c5f5433386660ac21e6c6e1079a4a9221fcdcb007210fa5ecc08917b1360e37c8d8293471b8428e851b23460dea032c0650079255e4ab89a2865b1a241968b829b0740045e84d818c1245da6bbc51f235d35d61aa870104de0e8409291a1234535b666b81ad0acd35a637091ab1ad11f0628c85bb0f824a926b4c35916e607e48ff4d678b763254385c70b0e4111fe23f913e9a9b09a46a64d658df224d21a5c5bb075e3e6434a8ea485e30bc41a54d5f8a26169c2d94d51802a12226a6c2c704391dce2ce87729a97395474e8db68d3b134434e4d478392071c3904d4582f2165a5c7c3870b292cc66b382b694571744753417586ca0fdc0ba83d093732cc44dc8a2b171d2cde2fe847d166d350e1fb909e9a830ae415b90d70d3132068b18c809a7f332c7934b3786a62cda69ac0571a6934f627b842f0faa12cc6ad86268f6f1b5c3db4d39840e09f25cac51d19392dfe2cd8b7e87830d4c160816307812ba60ae8192879b16ec1e64aa1a37217d21e6c3cd0e412a5e5748b95152e11b4550406b815201aa69ac0d9000106160c2816d0b760bf2699c6bb1b0634ca595c353165534ce35c8fff0c9d34be29281770b2d2ace7948ab29a5b020c13691c0969740045a54d29a002193222ac68b08aa193a653c61f194d299e8f28e9f14cd1ede36e85bb0f6e28f2288c5110571349667c902b189a0232691c33900920ae268fc3fb266d32a63a48ca88187030c07f4d1d81960e7a478c6031fae103489048e9914223a40b188f094cf1ae453386ba9a331a3c35c4d178dbe113a683c6410ea233e467dd1e5011933e61fc86911f8133662168cd899eb14f46554cf38ade4432676c5250b2132a66548ce5914e091c00c4ce38c0a181c5b94cb38dae1b7c36e844f017e04ac04381c71965336e43c8c9c99b3180c21a921899ab125c2fa4cd3811213747f34cd18b7a17d2667c56d12ed32ee0f6815a861f0b341879056996f0494227449f84ee47b424f4cb38c0e09dc0214cb1823a0fc41cd49ab93560e6a654c40d0c41329e29b86e2994b45841c34ca1a2f63402634c6df18d1322e21a8ea898d31b5c6344c8580323aa463cc42b0c4131d664e8605088d22fe313842b117d083e107862298d30e841cf86ab2459319662b86c098c71554217876d0c42181c3b14c618d56341262bc4fb09e60232629c085011207f2628cce901852b4e37e83fb15a5313648b8c4989fa1b02609c47d21d930267c384f71262212a5fcc0dd0c5d2fd648b808d09f61b025f8cce923c11e6626786b88a2b14543cc4bef802e00441284beba00e13545ea4be982b629dc29f4bd99dba4b148034bd58a324b7a5e8cc7f0dc52f2609381cc978b02048be4bc38a321b8a5e0c16322592efe015853e976b053c1d04ba9823a0e6a5d3c22b0a512dce07d8b7295770d748198abb12b92e8e750808c860b12ac18284ae9717154c57045658aca1f52422cd05253a477487d8845008e1a2434682b5135600dc0ad4b8984de1c043448f9b1707193432786091c512dfe23c8ea6959b03bc5664b698a322da25bdc0470569030606081828c23142c3084b7583ea00825b9c0eb00310a4e380826f10f22d3414944078e020c4c18a840690f30d84774417182e221e25b8c69516df1a4c0464b69a20a382a5b2c52505252d8e3a492388f5f142c06e87af0a612d86133823705692d3612181e296970b2c88845218a4246ba1c5c3e5216a167c0b1838a9693167c6ae47ff82c61ffa595c2c116552cfe7a682d096770d740e481c512ba0e92050c05701412ce695e89748c7b11e431e4b37858241b2597c1630a262c02595c47d0a26058c67a8588963f3874327455d8b8a157258ecf1306f52c067cf8f5e95f30b048c74af588f2165a364c6c90e3d2b7e28b91ae95bb03d47634ad985823a4a56bc0d115ab07e400c47938b961e4a568c5f525960bf2519c0831961174e39181bd1cc9125e042808903ed124e2e9808c870b3efc568436786ce04fc1c28497092612645194ad195a21c820c2d0d3030a2b4e2e38720872f1bec2e9839695a33a9c8694acf87f24762566ceab00ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1ff83d90d2e13845b38a21113e210c6398c831e7a26f26fccc0702520f4c1ff89ad0d2e37be5b388f6980f37bc1e98ae707b237e44b78a7f17b3198c5d8c99f13412c2e8858347016a12ca094c4ff07a60ffc1ec83db1c360dec37086db06b20d6c59f8b671c462b9c585853f02523df45a88a1fa5820e2450f4b51a22a4aa45ec90469617301c53f412996ce0ffc29f856b02523df40fd838916f1220e098815a82530ffc29f856b1efa33240fd802f025204fc4418b5117622c2c430c18f10c104a62b591d31ca604a40448f369c370f4c1ff8b671c46386c6f74e2389fe1a5c2708a3f1889386e1e98b6709fe0ffc1ec8ae71bf210dc53f8bfb18ee30c26fcc375178e03ec07590009bdf15c407a857896ef04e45bb488b910e22547b7888a913f276c7a789d6911f227c4474bdda0962a8216dcc0b17ba0b6c5844d5f9556479c1584cb38766259a64fc9911c6224ba639c98d1256281c7ba89709887275c33f89da987730d46078c37884a260a5a2d1e3132111a661e8c4508d22a524c1cdf9130511b65a28b2f185a11b461b4b4598762d14621496f9316280c4b789291eea2752602cccd13652aae18a83468c131b943044409881219ec3318a02881310245004aa3955611cc6028aa29883193c00282b6987302d41a34a91952230e42348c4098bb198c4f34bff84c2138434b8c5c91ef098447b4bfb97f62ffc4ea4c178cb22fec58489c91256015c46a496796ce259a5cfc91b00ae265a4e9ce3114e9247e5fd87c30cc626ea304c6e7123e285a23fc60919ae11fa188c2b906220ad24b3c98b12de0d4c5cf438b92f220cc52c880520b2274c4ed896713a2260c1c588c4981b2fec7934c07886e13fc63b8c31181a2fec48f8bff884210944e34bfb884610944df4bf3930a38c44914b9f931638c44944b35966a248250fc2790bae287c5cf8b53161a063446488d9214623325d7cd85258212148234b87a3762bb25bec877113221ac77d889a942707ec50941d783ae26ba5bccae31179284e372887b14252dbe50389f90b4627925a2c46118652cbe233846318612cb65978b2c9687021c5948b30966b38c44c14aa986ce265a524c3ff16ce04544fa8884822b227c08a8aa9149128a670d8a28803721dc4398353003621ac43b88950dca38c2597c8bd165e11847a18b08965f2ebc09e8b78965b2df409e8bb094ab020c13e413f827e051c09e8a48827f2d7c09f8a548e1f1c3c32c87868c331b9430c4b29810e02041a34b2795c6217a564ce43055d2246043834705712236430888d112221dc44a8887165e21aa54ccc970c5d2a5e3af801889a727644b988d713e6134c4c74a8fa17e273c4ed88c513a2357c4c14965a38625943374a878db61b840e58ac89507451c2c944b5896a22620d2c8d5112e275c0d289ee950313a47754a5994b2280a4eec8d713b227cc4c788990eca27ea3b5cc7304f3277413c876b0b3a27a253fc92d131e25cc4ec8f75141115462a883a0932b386c4ca4a759252198c49644ad8552262a052c0a50959296646989ed13161ffc4b74285850a1d8230ec61d051e26e251fcc77139613944fd498188a61f22414c55519390a1629e91ea82830a1430e413b9052050409d8b2c91271b0435d84fb09e60c846f78a87011911be4c0889308ca11bc61b498198622a2c2348c2c826f36dc2688d4a826b260409b8a59026a28fa0c5ca270c3a1194572800114ea062c59a4a71a0f6148400c4137826e29c453a4a4388de11a460f4a3f947e290a53acb4308ca2d12538c14102762c9c2328b2890c70584004886294df12ac776876094c31bfc3ab9001242d29463018cb2949b47645b7871e9497498c5284a23993e447c35c469d810a210218dc60b0c9e087418d869c850b062414289b8941717cc3b04893951a11845474885999a2252441c8851126139c441498194962e1c4c049f59132198c44a499594b2265409e89819fb62932437c86f05122a5c5418a8508c22a02442c4e509d6221244ec2ab14d5218e44e886291bf00e406148dd807210f244ec8df113a260446e48f98b3a33fa452c9f5141521be5118a6e90a7005400880fe8a0b29fc4378465182d133626685048cdb24844528928854b022c47c4291854a29fc1488a60854b0a941478853180e19b45ff4a6f94ea29bc2308a70952f0a3c511ca2308de11a45f94a2394462fea539ca8108c22a0a530ca6114e51d8654b876094fb29f454f866d1531386e09f8b87149526564ca8a4a970f11bc2328b869553051409f92c694ff2aa453f866d1561320636e86d91901384e48084491215305e6358c5f0cda305a708ce0f0cc6278c4f685a71405383e4f389f30b4e282225ac88d11361de433d84b49c1b4a7c95f87209c1323f423e89049c0b10848af847d22b9380e40687d293030364452491f93020b0448f48a5884a22947c94e01884246126fcc2c1124120de2fd88369beb1974273842108e937ce48b86c09be3170455a4b6d9d522db2670cae1091e330c24b90f4815302a47ef455d89ee15742fa43858a3a0e12054c42f24b242840198975260a01a404280a9091e33826f6cad30dfa37a42dd8a3d154e135c2448ab71bd700540be4de987e620d253dc6fd1479200e401881914f63e42527cad3075e2b3c8d98a4f0119379e28c8daf081e165a6f2c35d0ebe) (ReplayFast.packedGroup 6 0x9fc01c853d003e35640a9822f095e055c8f5415382a600e4894840f0bea10e40ab8b850b6e15da00fc69711ee183c2708a95003e0c6c61f83570952176c5878c3d097e17b42f98c47176e06ac0a3829909b21cd417c8777059e08c411982bf181d0d5e234840d08b21a7421c431b9dda44a423441dd818a0f4c1ff83d903ba1a5c2708b67186a23dc312914d0dbe1814168837b181e260c210831b187a42f44cb431b88ca118454a822f1889077606283d307fe277c07d80eb0d2e2d9c47b81ad9d521892062c3d907a6031410f824503ba25e40d6841f0e1d06b61e983db07b2031410f824503ba0c6c12181ad00e90c6e4bc8bfb0e1d06b60628245025207744bc83d307b22d9c1ff847903fe06b40578023168e15b4662864f0cee32ca0d6c0c507a60f6409483db043e09140ee8479035a0ffc5b381ff09960de418d856d090e33143af84f91616468a0d6c97914b206b461b904c86370f4c1ff812916ce03140ff81dd07b245fc1b98243046e0de41ed831b0a4a15dc37f85b724c239dc44785670c862df218dc4cb091e0054290857683ff11b485b8cd7198a12cc2db884f0be907760628243046e0de4094856f12ea07746e98b470046328c2fa81ff163d07761e983db025203141bc8237048a090c2b789750ad22d9c1ff81dd09be12a42f984b51b3608068e98b7883bb0f4c1ed812907b203141bc8237048a090c1b9856f134608044ba917f16ce0ffc18d92c103ba4af4447884103fe2df218dc3d307b604a41ec80c506f208dc122824306e615bc4d1820112ea15a418d92bd095e21044278aa086370de4121823712ea107c122821f07a6468c0968737149108064ba841f0ad22d9c1ff84792252103c6648cc516a2032c0ee8ad702ee05a410085f51ade0452100c89513ea22647c0889a83bb474c1f69006835b2d9c6038a010d86280a065c40f225206b466a848e818b04a41e98b6707b20ffc1ed8ae7019625e4062841f03ba08041bd86e1069a0d6c9608a590f86274c2564201886e107c4bc83db07a60dd401c88dd002a14843af8a590f86384433184d283bb10dc4bc9129081e129c46e843d06f6003401786e1069a1b6c0b58a7f24ea15b466285ef1522164c7078e1114b24c2c64f416b8aee103c8948791213235b2062cae7019625e41e98b6707b20f6c0b580c506f61b841a6835b2582296441c8b35100e266c82a868711ad03160b58ae70252032c1e98b6707b20ffc1ed80c51ab212c45fd8c2f1612265c24a822f186103161ba8ae707b20f4c1ed836904fe0804062813301e2012c2588bfb15162c240ee87390f4a0eda062c0d315ce0cbc16880c5006212c45fd82db14ea19b2062c32f05a203fc05f80c51b3618245be420181a62b9c2558bfb05722a2c618910b228611cc16d866c82d72b9c06583d307b20f6c1008d5906360dec1a686db082a132c057850302d6011c8ff848308fd05ae10083d307b60f640948ae70196356418d837b069a105405784cb0dc21b6c59f86df009a0044247816b198a44fa0b5c34d12f22d9c1ff926106ae05ac5be88bd12ce2cd461d899f01b2102220ac97916ce0ffc2598bfb216e30b44b38b35165e267a18dc3d907b608046ac847901962b9c09483d301a60dd40158153082a412c26580af01ca140c5968cc517ba1d7c00c82690635105625985f502ae214c8b0420182520f4c5b383ff07b608041bd86db0dbe0d6c44892fb099600f48ff8415227d22462378cd70f223312100c47901962b9c09483d316ce0ffc1ec83db01a60dd410084cb112203940789001165a247c5ee875f003209a410e9143055d2f764bc8a59209a21244c187db192e43ca48fc979123e259a596c6ff1aee3eba448c4cb09be2b9c5b383ff10a6431424784f911224a8c5964891a4c222447d2420188de42dc15c910b0965032e573812907b60f4c0658bdd1b8600bc29e856906f61b841ad856f258208046518aa10099370e1e98b6707fe0f641ed853d0ad20dec2b786e106b64b04096888f1ad222325eecae70a7a2aa61bd8d6916a1032e573812907b60f4c2b480cb13be03ec07a8bd5155201340a98bdc955315a41e98b6707b20ffc1ed80fb01ea4a8c5ea8aa909be2cb66cd84b4955312ac0388aa91119032e094856915ce0f4c5b383d907fe0f6c662856f01962cb46d2c9a30a7d2cb62b48e331ab233145b383ff01f6255c0a9904b009a17d40ff903f200a2cb45be40cb8ad211bc26f84cb096a366c8e9812d07da032c00a8da49b3717cc09f44b593ea12d265dd171164f4b2c08385ed200d2c2e620826d0046023408b8cba890f2d9c66283ff086e11b496584cb0a06366c057857702b639dc09892c90bda00542434a7f9cde17d251bca37164d288658582b88fff055c15746878dca0aa43318a0912e61ffc4f946098c8a2b1a094c3d9025209141e9823705a2087c1ff8b670d0e182453f896f1072198c4038f648d0f0f64094824507a608dc1218379043e0f6c4ba841f16ce28842bc8133180e280450189f7221246ec2758686980f1b943874a2196ce0ffc2b58a1394261c3a3c3c98b058224a2387cd3f12cd04a60948a2106f61b7c6e18a2106f60d340948d69180e1a5c1e983ff11ee1c3c3c34c0787a60f64573897914fe25bc5b38663133e2cd24abcd59209612ca3c3c787133e255a510cdf9180e)) (q (ReplayFast.packedGroup 6 0x16c1ed83d916ce15b4314827f01a20dcc0ff917f0532331451180c515c2105c22882b717f60d5c321891716122a2c6058c2f17da30d40d1809109860262068c3d307fe007c001801b00b60f6c1ec8b670ada03441bd91e5056a0d6c3c1811509ee3e1c4258a7f03da048a08ac3ff17f610dc1ab82db123503461ec83db06ea0de407882b5018a0a6421b81bb019d03163248e631445016e00d83d907a60314118897916ce25bc419880500b6227c639842501a1016e1e983d900360f6c00f80c5046225e44de88330fae208442a8b6712de016c0018115043e08dc121838b152e15c442882330d761b043468c56822b0f6c118897907b20f4c1bd91e50dc20d3436d86df06b20d6c59a842520d62fcc77381151ab2011c8ff8a9714c2114c0ea8f9d04da19dc62b8713023e45aa08ac2b9122e047c0ad87c51fe226a2062c00302ae0de40628115114e0c4208ac0c507a60f6400d8b6712f225bc44f883318e6109440280d18cb228ea062c01b06f2000c07880e506ea0ad41348b4b0ae1016e00d83d307b20f6c02d8231086e2d9c0688d59018a000c0688049008e007c02d801b23e60ab4155837b0ae21d5c8ff40d187b60f4c00d805b0462000c21b83ff16ce2fec5458c3308e606346188ca1243a15c202dc01b00060de407886cd02ae0f4c1ed83d90036016c5b38437000603c403880c587fe25e405cc967113e305c4cf405b86f2034c00d83d307fe0f6494b82b5086e25e46488b6710662fec60587d70a6a260a00dc0030ade000c07a856b00b61c1400d8d6906f608dc6d28231086236144d1860d242d016e00180f50036369400f80c507a60f6c6b4837b195e1b0425186bb046e0f646ac84311b0a12442b5852b02660ffc3468b672346315c05c8d2f02b2175c13c8b531766016c58640c5800603d4118801b1b0a15ac0628705134635a41bd86e3046e1832062c00301ea006c6d28d850ad6007c1ec83db1446268c6b4837b234634cc3458645056e310448b8d5b022e3e740bb80d08037000c07a82310ad60f641ed83d30036268c2b792bd1efa0ffc5a88b67143d006e07a8da4800704e400f80030462006c0a283d907b6031427b81151ab200bc7b34115803e000c118801b018a13dc1e983d9022a04e40a283db04221614257840f087a0034121837b0dc21b6c0b5421189ee2d9c1ff90f50aee155c2df85c30b6e245c0c086bf146e00d48fc8068827305140018231003610c46c28115018a15a438289a323fe1b8c1bd82110c1903161e9801f000608c40a2841f022a0ffc1ed81fb02723504100821f1ab62d9c0628895110a196444b4231848a08c2100c37b06b20c4200dc145022a007c09c801b086e454c12283108037051400f8115040204e470b8311257a0dcc789801b0ad21c12100c245252204fa00dc00304020f6c0fd83d9028a3df41e983ff018a006a100c3d316cd031610080c486af43bc8f2806e828b32ac0a2431b9ab61f5215fcb47195e312214cca93031b0634545846b185906362388463151905161e983db07b2007c08a8003053215ec0a284f7029b12cc6ac8a6e828b2d9c1ff81451ab2063460b8bfb169e0afc44a814d16ed06365b383ff17f630ca0a2cb6707fe051427b8ae11dda11ba0a2cb6707fe2fec5a78a8b0636051415f8b0910be17cc2f7818d08de2e7477681b91cd90c6e560902500e21afc23780111cb50afe5848b4f175a050c43042999b4a000e001803906f2045400f83db027e04f629e813c827f229c83c413d90a62372001c379003e000c015812da3ca0132001c37907b6000c19781150621000e1bc801f022a03ec00185690e0a4794563804d062214e46844003803e0de48f283db03f603ec3138375022a0f4c563804d0622085c1ff8b670af2000c2a08563027e2a4c44b8659221104a644b8d2b1135045600f83d307b20f6c08a857b025204b409e81ff848a090c21b843d0377103c425413d95ce0dec21b86e10db60d6c0b5884a825b0f6c1bc803910a6033a094c3d307b60f6400f81150af62d9c1ff8cab025204b46ac88cb027a0ab46248b46827b2d9c1ff8bfb169e25e41bd834d0f062cd409e80d9117904b665581bb043e04b427b81ff095504b65fd812d111506ee65583d907a60f6c1bd82b906b61e0c0dd8ac109ee224425541bb91962fec09e812d951605145a7412999560f641e983db06f24794423832f05a2034c15c910b11962fec60590bf130504561e9801f16ce0ffc09482990a7a04e42b483d907a60f6c096824506e634cc34586770ad214dc7178645188206ec08a889510e621ac5568876825b15a45738aa906f6212c370835b025a4b04447888c853304a41e9801f16ce0ffc6d283d3195615a41ec83db06ea0de407d92a323ca2b1c02680691922232c09e8d9b0a72182435c413d90d62254443842305b504e60178ca31d6a0132094c12907b60f4c1ec841f0272087c122813c84670a9c22a8916827b2d9c1ff8a12827304a429e83db07a60ffc1ec8b67134607ec5738aa906f60d6c6b483891efa2de2094cda506ea03ac07d8adf0af103160628143027a2c92062cb4102722d7a00fc0c507a6007c122812883bb3c046368cd508b904a634b83ff1bdd007e062812907a60ffc0ee869716ce23dc00f82319b660dea0a9c4351b4d007e34b84e117be0f641ed83d306d2) (ReplayFast.packedGroup 6 0xeec3858837010201bc4424609825a15a41088419132e26dc4d489af08fa431a136c23704d9084637d8245046232ac3118039114e1b7c3048e60826f04dc1088887917a265c4d785eb1341084609687930422221c20c42118a2e091410880eb01f63aa42ed862484230dec0a9853e826f04b42e08d4b026e15b466a412d825a084407a80f101a622b45fd89b30f1242fc32c89d6915b09143664891883e42fc4d047c58db21b5c31292df22a6332220cc9c71316234c4f6878702c611f47654211825a10641aa86fd169a3b1c11b8211043e0f6476a887d050e38d45fd887308e5084676a8210883322bc3e288470ae204b445787c5108e2fec21b841907b216ec1e6837b043e08dc121917f0a4a164423c92ad08e6303440487d1132e126c26f8c950f4b1ae40fa81ed1d3d11ce4c5892913c627fc16084491821106609688af0f8a211c1ec8571086e09842dd8bfb08321e9458a8b5508e6063c36c8bb90b2205642f992ad0ec1211e28c801b1db91f161228ed50dc21b6c36f835b0c4a4b042078489255215ce26b871c891700f456082ae8833235446488c513e2234a096c12d09160d5437e8ded083215cc3c2cbeb1f5a2f52245c41909160f6406991db0141122e20c812d0aee16ec5f580fb200e005c083808704fa0de456344738b76211a20cc579025a0f341bd82450f0a15da096c12d0af10a1637e839f269e1c82096c12d112222bc1aa86fd0832099c142836790a611ca142c8af07b204b476390ef0f8904b644888ad07b2223446e88af06aa1bf420c82db15a640ac1438a2f025a008c14284fd011904b6133835510fa03ec096848b23b6023419f84fd16e6372c1b38a291239237644888af06aa3b1c37e82371163090c10848af87b22182456c89104c2226e3c489b291330dec4ef86db111f0d644474891848a224411891eb0c4d225e3a68caa912333d444848938a7a1892448c24506f6054c4ef488f889a2b12423c84715a11f163e2887e911719644fc488784c21e22442cae525b2000241bc8af11aa22c446288cd11a61bd41a9850d106d21ee48d895f136e265c4d0897d244626a437a86e7166d21de4d28ef5134121ce3728d3e889b09f42268dda90d7354493a4861923622f44af8997134a25f459589a8908f17bc38547c5923622f44cb8d35134102860fd80a08f0b3b742dd87848f7b07ec372887b14291e968778ac11ab201bc03882b30106003c13e47918db24a923c4c6e51072201c4cb85fb180103464dd89b301a226da3c2cb511d4d1e0e6498d270e3d1dde0de87208e73352c72a85c10112381a08ac9a912b22682050c91b117a265c08a80a08e6f06040e18735838a1c82387c5d124411b0e60485708d3b039409081b30442099c165468da14200c40258069095602148484687848a3b1c07281b304ce0062327c2451d8e00e41aa82db0dfa26b41ed88df01fe02fc1cf83fb0c9218443a88cfa8c93091431ac9ad0aed18a601c86cc8c231b7437e80bf0af61e1409b931923ed18262168b728bb7054c89d45579b963fa2295cb6100311486904839c892b1c0c1aa801904ce0e7424a83a080bf0f6c381835519f21d44320879317e23ebc046891718ae12bc2558d5900be10a400c91a3115913667638bf12345134e381835519f21d4432088311f5e315c18244c3867e210225fc0e5059508ce07d80eb046512ee07a8ec7046e36145a683db06aa31fc8d181191bb212ec27d904f02b6008c1568893073512ee35c91f91262210225acad31d3d04ee19f813a895b13dc37e8cf915a640ac71a84ab011a3eb40fa84a7992a123a24ac1270c29121e13582a71a1a11b220cc6fd097633a45b142cb8e060d545a68ecf024249cc2ee82cb003210642b3428d9f2a4334146447f8a4a1022239c60d20fd11c608c8879251e3b5a236c2a70d750e2e1aa83db074236841c5446b88121e24766446988120e8c1cd81c91cee401a232d34f0b25105e00282b8882b05542fa4409a12e49cc2c943ed89ee15c21dbc15705690e2e1aa839d1d8e0f4c6c582988713099c15883579652450c6c5804304390b6e37e83f91afd0a661d09009055d09b6371853f0826183206bc0d723c109a64ab8a20846706ec00c4211934625d43718ce9163907fe28c8bc303ae433496f41d797863b746748f1283ab3b1c07a80fb0dfa0f6c1aa81bb16e6099c56341bb88523eb403a418d8dfa31fc4ba8f13023237641cf83fb030105ae2fc8634828b20d456985bb14f60fe47488aa6827747e445c41399ec214d421389c2823f1b947aa41179dda3a9c9148f2b1dfd045643f81d71179034680c891a8173182c6a6409989ba1782048c7610ac615da02dc13b1496291200fca0110f634ec4fb401b96a21ef2001c0031b72007c001805b00360f4c1ff83d907b625e45b38091013235640238049018a10dc05c40c589ee12cc53188408133007c02d809101320f4c1ed83d900362d9c1ff80c50532302421b40c59e6231b435c4099800615b402d409187a60f6c1ec801f0006006c02d8b6712f20ffc2b680911ab202640ff917f195e232c35d8bfb0cee302c5c3920481330f4c1ed801f0006006c02d83d916ce15b40488d5902ae0dec1a6878301321f544258cc5113902664bc83ff17f610dc4b38b351866302c16d9205124646ec308409187a60ffc00f80030036))) (q (q (ReplayFast.packedGroup 6 0xdd41228ea90c4a42ac20f850904021b9c4d0420190661f5c29989a08273007c0ff856b027225e4100821f08fd121e2b78ad3169a0d5416d86fd003a3b548d98e3502990d662ab862483ff121c0ff826584c226cc4db89a513e22682100c37b06b21b6c226820105620124132448783fe007c00e80f50596087c1308da5083e3012165c0f51ad20dea0ffc01f003a09145ca813901a603c40728ea9112218920d2caa71d32165209ecc970a6504e600e8ed51b9a0d641ad8b32803f007409c81ff0596007c09e875f0322136209ec01f059607fc09e821f1b26069209ec2cb02720d5400e813d1d8d06b6046849307f62f2209ec2db027a09a200fc2cb03fe04e41aa8569035a3e5c130821f0bee1ef430c801e859707fc09c801d048a26b4763883110a60b2c242c68d0c490b2e37e843311be184407f41ff8596087c12281ff12f211fe4d989bb202a332c23841ff8596091411b81390dfa0d540ff82cb048a087c09c83550dfa1cdc130828708fe333420f83791b490e5645e89b7134a25f41ca89a888ff262c46989ff13da278c1cac16308922e82165c1391d8e06b40ea81450ae907560698a99134106b609c81d5003904e600e82cb027211fc242821f046e090c1ca81a50ebe47fc0d641a592f227744d981a5209220ca1cace55072a0eea242c47f027215ec6db8e55077602045a18dd1001e357a23fc1390df60b2c2b4851704c21ef441988050746087c00f84719dee26da1d1c3a301f62b1c234cd0908990e8e4ef888f06f504e62bc81390aed02860508876873335648858031055e295403442659556399c38f4139803a099411b83990ebe16ec28c8b731d4e4c1c29f84a3027232521ccc265046e00741ca8379025f268c6b4812e872b02045a38b42825f3614097818115ad099644c80fb158e007429e895704d2099418842cb803a09144d682cb0e7215ea165c649003906b63af851f0c1a42aa09dc6d7043904e618b869b0ba504a6733872281b32a6c4d440a1917a21fc06c89a0803b0f6c00e406f80461484026401d87a60284037800306aa0074094813702762fc40c881391a0906461aa832f051904ee00183551f2a147c3818245071609ac94484091cee3b3209bc00306aa3e5428f8ec7046e09145f890cd258104a603780030e0602841aa878506ce000a00ec06f0142000c1ec8129169a01c409d819117f625e409b80e5003a087c11b917f035a1494960401d825204dc072813b00de000c050819107b22d341aa83690596099c135847f003a0e7c73b928912690076135826717f610dc5ff80d300e20df436c92df003212143508a7917f610dc099827f003a42fc62142cb80de000c0508129027606445fd843717fe04dc1c586d925be0b2c1cd8e77201204742c982af09aa245a165c40906420c4c35d4211a0120e6a09bc06f00060f640508129027606444bc8bfb169a01c4763821f046e04dc8bf8487035a14942cb92c11cee11c41cd8337039b0c8435d41ada55a34fc1084191969a0d541228ed501ca06b43e28e6082770284037800306aa03d476a8846825315dc050806f00060f641aa81170c1203ac07d81910af214f43c2813b025209ac1cc839500461d845ea80d30be632ec27e81cd1a9d04a629e8bd508f214642348083010e0c5c0268107145e0e8c2c983e10bda26540944211938e234c49489e313fe1e1c02b844915fd04ee0508bd500de03ec5f5848500060d543c2819101a60f64563826b07320e5435082cb0276084404685f3039b17b40e6815d09321b944d9449990921d9c45e8b9f03250b2e29e91db04c213845938bff18e22c8424c8996832303ec07580a1048a2fac21681ac814301bc001870b03220d540508d0501ca04e6133826b05950286037852b014210dc5fd8bff1366000c0c8870306aa25e438580d3065e214c30684b5043e0e2c1358c25110e04ec2a684f5011a212409387db1d9a04e41f0889e8a9b1ae4350854d19a914ae050806f000606443818355048a0dec1c5826704d612fc037800303221c0c050824506aa225c1bd44958dce260c50c40a180de000c0c8856b0e060f641b380d323b615a4050441780061254825852a86cf0d547638237048a22c20eec32f06cd064638580d300de06440ee8245082d07760c8806f0e16034c0ee8416803b2a7c00e8b16882f22b44bc8a8e83bb06443858629195506460c883790e15064638580f50af201bc00183d90e1603ac07d8789106e22b445780f5111a034c09d804d11ba09ac10881dd22e2105c0c848dd8e1603d407d8ac6915b26cc37288ad10421d54407842313922704239c6591b3106467fe847314fa051c0c842118276084435c48af8e1603ac07d883701ea04f20c8c7c30dca21243b38659131a23540c889ee915b27342c58a06906f3aa431147898e160f6406880fb01d63aa4449470b80de000c76382450c12087c5fd84b48c1301bc0018ec7048a090c11b821f12ea107c25ac8731365084666986a0826f25e41308839180a201c8078ef7136504b62d38db480df0f6409688310c1201bc096821108321e2432c89d713de272429789f880df04dc304812d04221d446db806f096a39546db86fb0ada0eec628832f0102090c015844d159101be09681371b6e1d4403784b595a6313425a406f825a08443048bfb086e170472a86fb0e6e) (ReplayFast.packedGroup 6 0x3ac07d80cda0c6360a065c663133d017e7cd8d0b0baa081c1fe404d819a29c2002c01d000a013402f800306aa1c0413790f9073a071c201808b0642032c3e6829281970d5487c8701073a071c09592470a4e2a0a02fc05f019600140268571003a146414940cb80be0d5400e826f21f21be41ce81c7009a04ac92385270b261c6c5c1405f803a1be408a805f026e26cc4d0897910661f5c2128cdf18ba267a037d1810d4e0b7a02fc3db009a017c07a8edd083e04dc4238d6906f6087c25a405f800a15e2026c3db000a04dc4d986e510861fa44be88bd134a26bc93889a8800b007400283550e0209bc026805f00de0f6c5a6887901420e2c11b85251bc502865278dec80bf013400e80050e020d54137839d21f2071c0378b4d10f2017c1c58403234640041908e630ca9017e00e800504de0d5487c8701073a013403783af05b62d341ed929707b2246c45e89b312fa26a4911816300be2c044cb405f838e395c8d981f500be17d2037c577009b00141aa801d04de43e4380839d038e0f6c73b806f0a3215bc95292392412362c006804d15d501be2b7800507b60074380835504de0e7487c81c7252e0f645b19239145e1b74305800d1d8e14fc59c80cb0142362c0378aea81431c04137839d21f2071c16d83af1cae007c0538d5915d500161ed813f003a000c1ec92970df205dc4bc80a103220f346b38a3d0b761d7c002830305fa070c952852723460dec0ab82b8832325e438387b3123622f44af897d078226a2050c8490fb602820bbc56f003a000c37c8e0d07b21f0439b8783123622f443f895f134a25f44d4816316b904fe1ec801d000602fc1ed8860817f0ebc37c80be826f4a5c00e40d9917a21fc4af80d912f904561968f9a81af246c4d9895f155a25f205fc5bb156e1efc18140ab89d60f3a02fc5ed1c6a017c7d684aa80bf330c2f68a6c80a72a145218a72803b0f4c00e401fa36612ba00ec3db003a007c00183d906aa014c02f80ab017e035c11b8243027d035e001870306aa0074763838b04ce09ac146811518a2214c0bb40bf80060f6400e82450c46269c6ce82310c0a1a742bd40ab803e017c00e805307b21b0a02fc053003e017c05580fb01d600742b580030e060f641aa81bb082d02ae02f801f00061c0c1aa8ec7026e296c11b80d71639017e02f856f003e000c1ec801d0976014a02fc01f00a600741ec8c090af1014e00f800307b20d5434b84e101561c0c43e805f092a014c10f824508fd014e029805f003e000c0558703003a0e2c133826b022a214c05f8c51032205de01c8c58817f007c05580530006017c381838b04ce09ac08a83d906aa21f42708697092a007405f851f08d502fe75f80be822b12fc00140bf90a602fc01c8484817f214c069870301fe030c05f868d1d9a107c1f08535113d02ae029837900be02ac00f800307b20d541c482d11366138434b82610f8630dc60e40ab803e000c02f805307b20d5400e80ab0ebe15dc07280f10032099c3038357043a0abc69382108157017c0ea805280bf014c1bc8053003e000c00e80fb01ea0f64563826b0a7a09a2029c01f00060f64763824501a1007e1ec801d003e02ac08a805300be075c269405f803a0de44d6805e80a70454055835505b61bf400e801f02ee014c3af865306f2075c0ee80e501e2080448b801904ce0a620eec6fd18a2003401c8031050a12cc25883fb09f6353a0ebc0ab1b7207fa029c0ab0dfa045400e817706aa21f40eb81dd01ca03c41bc805284031bf468f40538dfa0d5471a820100323eb402983048403005c133868d0439075e00f80ab0dfa045400e8177048a188c30281d70ae107fe00e864f1955075e09c884a82ef0d5400e80f501d648e41338232822b02ac1aa801d1d8e08c411b8243022a04fe5f88412822b02ac7638243003e08c408a857106aa00742568576822b1bf41b340ab815604546dc813e822b007c0558115027f26cc4d0812f884a03164db86590f8502ae05586fb0ad6145c06283790745031600f80ab0df600742b581150a2e35a4136837a815703142b880ab003a007c5ca80f51b0a36940978d6906f608dc8d1917f03ae04fc27d84f3094628ac7538c571d3e245c38c846d064504fe35c868f0e2a401c0bb8df2825f007405580f51b4a107c5ca80c5025e137c00e8d6906f6087c439898b11a627b44f1891313ed04be055801d003e03d46b4837b0d721a3c7ce8d5b0d810316055801d003e13dc2b78db9025e16ec1e68c95082a0dec0fa8243109e0312097cdb90ade13dc097841506ea171c2e289170d7e1c548c68304825f13dc0978ae11196356409c8015002224f453f41399986123c87a808b0d1e174a097cdb90ade13dc0978015081e12bc6ac858514fd04be21e85530486330c247908106f502ae2bc8577003e007427b812f0b7632548038317092e06e482e891701563502097c01d025e0de429e88cb19c2005c1cc412f89ee35a46d2837b046e04bc04080cb1081045600e8245134e04fa00fc3d9003a007c0ff811506aa06cc5a682670272039410084138bba0064866841300e908065a683550d0e18148bb41399d9e0fec0908b4d03660d5400e856b0df63b1c76a80231c6a056c53784871a0104560ff8831003e07fc2b5813901a608044bc8114893324844cf89288403039407880d30ad6)) (q (ReplayFast.packedGroup 6 0x1bf41aa82930272214c197860d23f60e8209cc0cd0526000c96a81810f2615a40608d73048623a409c4293830203341498d930af50a4e0668005051b0d546718f9683030f6412480cd000606045f780050dfa0d542a881d68303033400287c704920334002835518ea111c37e850f024a06041fd83a4850b07e48d441e191de23d443388ed03c22282066c0cd0aed04ae46f86248223324c1678d270e4a021c15240cd819a15e2075c0031c2903360028355022214e407d80eb019a044400180eb000a2b4c09585390dfa0d54227411187a6044209acbef174d04462bc83d9050a092408881350aee000c1d78005159e2b4c37e83550a6e014419891b30ec104d61248003051a08ac5f78111000a04d46f68528826b0924877800515a6000c146822b02fa1bf408886dd145a0a141d783550a3214dc028833105263e6c2f786a5031604d442f4293a5aa0a4a146c111049215dc28e8828850b15e41ec828d0492001437e8355000608ac14288351a2a48e2142c29904920a34001822b17de001408882850a510a660028ad304920a34001822b02fa2fbc37e81110dba28b41aa90ef1bda14a429b8903050e0144149ca0b00b7062c02d885e851b044412480050dfa1b745698a2d047a1b741aa800316c60f9c13b428595a61bf429b882314de0a062f691b307f21c82040c081068247a2088c1110aed09b600182808103020489c41118222001437e853f04da3b1a140c64523d909b60018cc700763f4a134d1ed04b348b438f4111800a0d5437e86e30492187c08842499d8e0012122c4ff0ec100161e9800484870d0c0b041ff83fe26ea11bc0e501e20062119c90512021674483406b9d0201ac3b0423191fe238445188fd1c12242402b84271625089e6298cb883bb265c23e89a883af331c73541d586a64baa08ac2c1009b38c47b48b90808300cc178400587b6001402680410006045459e856b11f605de4d986671761045602080050ad61bec1ec89a1123625f44af86e706a60454160927b1721045633b8adb0e3d03667a68318817f277405f80d90cca228c47f890710d21d9448240d991a627dc4f689d50eca2252026c9bb008201344d9811517b101360268041000623ec0ea81dd134219a437380d9135e13ac77583d903fd036672a81770ada0f8406c41d583ae221c0eb804d0c0601042ed8249000623ec0ea81ff8652246a0ebc00311f6010437d817707b21cdc3c1834303ad07763018ec5144a0ddc5e341d580060d0c27f8c77143619a4775404d87b2013208ac0030ad60eaa020c3d9008102fe475898f0cca262a020c0410df204540ea857100060d0c02086f9075e1e0c0ee83cd0b76359c05f830305fa070c19892a50b2a128c25281ff25aa3204108c009123507fe36e82810c49077637c878306861cdc47d89bb03af246c19488bd12fa075c4d441d583aa467c02041d580821be400181d5075603d476e81530ab20b2c42341538c06054c5e141d583aa07744d989bb123619940f3c6e51072201c1138f6483bb000c1d58b9510c1075e16081631735071e1608e96834b17f40b1844a8323058c289844a80830f64020413983f623cc5cb405f80be25a4379897080bf1bd437b89e48083010400181390322017c1ba8d68832304e402086db00060644430865300be0d6c37080032582411c07a83aa832304e400192d5113504e602083731b6502a676d80a8809b000c47d89b7123626ec32f804c8083010400280f501a62684068c2031349013619486790d5e20ac416881910220b9c12c89548083000c002837b0082013402fc979134223ec4d981c7123501360018bef04560344026845b00be146476e92c109461b0445b8d95195e33c4441405f9206060c1ca404d90c2000c026404180be15c4020837b000600145ca9259026e218428c8edd1d4e0644653813f0e2a1ae435d80b517d101061bd821f000623ec4dd891b136e01044be405f86f6001400181d704562fbc0ee81a509ee04e46b3805f192904e627b81390ade2e2a0d2c37b03ae07740018bef045621842dd8137034a4b020eec003043e26cc96a918083af0dec0028003049a07740eb84f7109607fc09c85bb0502325424081e70b2507fe27b8015081e232c6fb8dff14fd075e2b781d710c1079e0fa88b720b90776001837b205a00141a181d503ba31e47968d590f7638dc0418081010a13e4253801e83bb15bc43d81d78b760a043db8a5683ab000c47d41c792be26dc4d2897d06a61bd42fc87290cb506ee05a8500832339dc2cb85950ba24b2209fce47091904de8388488824f26a44d088bd134a25f44d792230dce079a02fd2750f2101368d38edc80830ca4020401da4b22fba002c3ab00070f4c1ed8003009a001400e83550dfe09bc87c812503660f646ba805f07161bfc137829921f2049c16d8397233e023465680b523ee15ea02fc0fb15bd013600e8005000635d476340038006001400e813700be01344dd8bd91365035e02382b8809b01342b58004809b0f6406b857b009a0dd409f40d7800600146db8e550cee0f8409b80d6809b06442bd83d90006001400e91bd1b6e39541dd81c71652070c026835b150e114c32391a30561013600e837b046e090c0264191826e000c002801d00be26cc4dd86630f86107c52d41779caa49840e183ba827f000c002801d0a2e) (q (ReplayFast.packedGroup 6 0xc633808d089e147c7d786ab006200e627d83048063000c002801f001200742b581b30ea2319c933835502421bf42278ec707b2147c7d786ab01a614240078071087e25e411884190c5e20e44eb8f6b12410076004919f07b200140048031003a000c01c822b0dfa0d5467c882f074202042ac8570810316ec6f680c721e900e600286fd003e00240188ec706aa0804083925b0ca616ec55b815521e900c600f8009003a00c404880050dfa0d540018cf9105e0e845f7822b04020544040871d273e075c2948537120600e45578e7f1e5a08ca048c0050dfa0d540018bef045615bc0604031800a0d5400f86fd1d8e030c05b401d800a007c0048cf90006007441780310122001437e83550742052c2b88ca71db902460188005001200740018cf9105e001437e8355003e0e840a5857106aa08f4126818c806300741bc8005003e0d5437e8009205608040018cf9003a20bc43c817d176a00c402dc5bb21ea2ada018c01f000a1bf41aa8003001233e400e882f006221e402d86fd10f20242018c56f003d00760048005003e33e4001801d0d5609da00ec00506aa3b1c37e80b680130f6400f8031001200140d981210ada09c41aa8003003a0334011825101e200ec0ad8c53211602fa066c031003e002400283551b0206cc13882371d8d02fe3b0854f1a6d00760028355006206bc004c3d90062001437e801f0012007405f80a10ae102fe00180f50ab2054c76e401d87b200241bc8009003a008c0188005003e1bf41aa8003019a191431f8647231a03ec09a801d006200141aa801f0012008c06686fd0c7e191c8c680fb0d2602fc08c893b02b62dd409340fb8046000c07d933f006600ec258856f048903ee6538620819b1bf47e0871d05f6056c2f78226803b00741bc8008803b00141aa8031003e1bf443c801d0006002405f8bef0a520d0c9188f2d11f502fe301805b0c4100760018005003e0d54004801d00621bf443c91210dba182c789853e801300c4002801f1d8e078c0728009017e09c45b240bf800a007c763835501990026002801f0012496c7634009803e00c40028ec701ea0d540f180e507b202fc07d83af1922000c1a186fd2002155c96a833101a6055c3b0804b001219b207dc00506aa007c0188ec7019b052c87c40bf8dfa180c1ac887d0c723592018c031000a1bf40018355003e15ac633926703660f6410b82d71d8e1aac1a1800f1ea6055c2b1830b0ec2012c00484988063001400180310416001400f803101863b1c07a80be81873b1c07a86fd0006030c17d871f23da297c68440c386aa000c49d844f14be48b205bc14b074100c600286fd06aa007c1d0814b000a00c405f8003003e00141ec8ec7016e2fbc01883550dfa21e4060c52903ad02de0188005016e02fe0a28570817b3aa449a40b7800a0d5437e801f10f23b1c018805b01233b1c126823d00063aa405e405b8c3e155a018c00507b23b1c37e8355000600c45e185590c3e3b72018c005003e0d5400183d906863b1c10086fd10f205f4018802d006600ec7968bb5050e062c4514031800600c4002801f06aa3b1c1ec801d0dfa08041d080eb0ade016c38e8e590bb2133c01c405b800a007c00183550dfa0e741fc8ec707b200c4075801d07424e7c34d84d10073054429b87608063000c002801f1d8e0f6400e86fd19b5007e1e98139233e0f6400280cd0272007c02d80910006466406680050f8e016c0608003000a0d0c09c801f04e603341cb812b03f602fc0158031007202dc0d6403980b602fc01880cd000a0d5409c8d810072428409584fe817f00140668139003e016c04883551b02324407d8979025620e440381fb00060d0c06986fd018603fc2fb8125017e246c00480711ab21a34452841f217e185c444412b819a04e4002801f19221bf402d80fb00060d0c0488db70c7e030c96a8031042103ee002801f00b604e413880cd06aa36045b940918dfa0d543018da90186237c126862480b70f6402d80fb0af5016e124801f000604ac6eb803b006608ac01180fb000a04e4066835515a636dc72a817d0c7e191c17d92d50122358402d412b800a04e406683551e1a1d3c12440fb8272033412483d901f5007e1ec8139233e007c0668139025603ec2bd401f819a04ac001824304560014569817d06aa04e46c085c1075e3d0456780fb06861bf40c086dd0bee014496a80eb1e5a00cc00f81e08487001409c80cd0c0606061aa91fb21f103ee00286fd06aa000c6d4851701d603ec142412b87b204e48cf824903020334002813906aa43e409280ff00624024197800302560b441a192d510c5060600280cd02720d547cb860b1b022dcc124412b819a00141aa81391b52180c37e812b049104e6002800302720604105c20b1a2a47b47e04181800a060409c86fd0006092419782688303000c09c80cd000a1bf41aa8f970a2e085c1368258827306041bc82430af6033400281390c8233e43a881810dfa090c1468c51011a00e4015832f10a618341aa84fd01210a361218181000a033437e83550742049407f80390c4d090e1ec8243000a1bf409c80cd0a2e03643a8835519f219040c0800307420a341a09369016a14f42ad8760851b001467c80cd0c82319400191db1ae6240c12f800911b5090e00280cd051a060209cc3d903020de40028181019a) (ReplayFast.packedGroup 6 0x1da1c2c0ef0ad63b7428c8e1707220984137807785620ad413180491ccd01b6088806d00ee0e24077856b070a09e42008170871315ac1c4888a8803087c07786e51072484442188070ff61fa48c98401043e107c7934385843e1b9476e841f1a7d01de0368111000615ac48d80770bae09e4172888b01de36142b5845b0dca36ac49f822d08ce2f82172c56b071105c62b58659071227ba03bc0ef1b0a01948f8860f0a320f5c0b88de300ee0982036c111123601b44d792110ff60f5c30780030556146c2b58319039d0aae07782850a7d01b608882e5135e0f5c036801f18fe011c15a826f24221fec2b581cf8cb20b82036c0ef0ad614fc13c83850c1e4af437285e91b56073c26f806d07ae0704869815b04c60aac13786c104c101b60d08561005201b405382b885cb04440778edd070a0b946f34385a36219641c289f885cb03bc2b583d71dba107c00182e5127e1b441b583510c3626144bf89910efe2022172c56b0a32000c49f92111b3e1fec2fc82e104de0ac4393826285c327245b790e684c7109c15a411180061b943078263087a1bf4088892705c224945b4843e85c315ac49185130b3a20cc3f18cff071224aa088c43d04c6100c088425383f203aa088c3d70c1e10fc07780650dfa15ac1298249022225d2129c60f087e03bc6c2806523e2080437e856b083e094c63f811184ce04447e6425381de361403291f10ad6000c37185f70c2e200440587e90f521e3c2298acd04ce497c5da815104a60abc02a832505c20b94116920688a70464777839f02ba0f84229846b1b1e251c936898488d72624936894a88a7261c9368948887f03bc6c2806523e20b6c10086fd1dba14641528bc302e2400c046860d00921c4221ec91b04c6100c21e43198dc21b7436c826f191235f418c9280887b0f5c032843d003e31fa032c0ef008e10c4032401f84ce3f3442c801f0e5910f62b58389000603bc29f841f082910662eb827917ca08b44a989511296253c275850680ef03bc76e84311b0a47c40b8807704ce15ac1c484190dae10f467e821d0736450c8544171823205c221ec0ef1b0a3b7421891f10a32473c753922100ee12041338917043a0abc693842782a20e6a20cc0ef0a323614371860d04ce0e741d0840902a240d2131c91b0832098c201c21f2301098e13180030ad61b94201894b1282251c899894884c7000c2b58263242210543f0841f084609244e089c3138a272428488f884c715ac20b8262883303bc76e8417883e1f0a20ac6e522323d544a743918e1e1bf467c8b890ca602346bd89170092056c15783911b9639aa209c0ef050a3b72201c6e51072201c88c822d1dee0e141e0c42313910eee13790f8874b08b416543a3806e0952165c6e505950e6637e83f315750e5e98386fd15a60f346f48a7b254a209c73b86890c5643e21cac7030836407413792e110f20bc40be438b85620ad43ae80491cce0e6a18bc519062e0e2c85d873b0ec50e2e28c831703f20d746f1438981de3614380826f0412266443c860b15990e161eb80ef04de47948cf8209056a47cc29f8029250a054419b928f0341098e137870101de092436e86e10a36322442c8bb5023a054418c826314ba0aba1bbcdf71c6e02bc259432d84de1d5c56391f1065a0caa1bac22101110d9e133823505610d7e56282b5177e2b1a140cad30dfa0a021adc23f05fd0cce13583328113100c93980890f610d6600c8c7f065d0d5e1528de505b6080404642ff808e0bfa197c3610232039c100895a865b049487c432985e22dc2191c08701121a8218cc08b064241a218bc5190ebe1cec3b18ad486170cec67c86fd05e20bec43c91e918ae08d411f82f5003202149848f9c860b055c29f42ff80ce03cc218803c85f733e437e82af05e201248f442f187f62ea2087c403021d0b5e1f9903285a3004c1af826724710b2e41988bb0c310a9628c85cf21fd046e08d8572853303741b8429395fa18c458d428d8dca08b46464287869e1eba142ce17253509c601383de82ff0fcc6858d4317e205fa136c5190f6e36fa134c22d0c31096628985b284a30d446cf40b9846a02e2124c56b19e509160018c668487000c93340cd8c160332119c5410ef103d6377862c81d703ac70540b79bd6431200dc519016e006c07a423195824094360422b86ba44ac786422786ba0fcc1eb8bc30be1084628c921a826b3e5428f813483cb188c36f86dd03ca20da105c6d710f23aa20ffccc919d907ee216843523e21d1c7548bc283cb33e437e81191bb221e410091e5032e4c0c8f441e18e3a39f42fa41af8a3229ec41a85bb035e16441fc84d703d506be53d8835192a0fe473e41ad8b763a8a0c6c6fd06ba0fcc8618fc1167613742ec851901462f0c89380bd0c0a10d40a941818f26172c43a41539dba1d8c2bc414582f6379a09cd22f12ed04d61c7856682571b5c09581191d5103a636e80e90a7d04ae36e8d16824f10d42168b6c810314640408bc281ff2f3c0ad40fb8b2e4aa42c940f5816e3b72066c35f0c71031e15c86cd005e189a061cc690c45030616d86c8817f1b641c240b782be2faa048d15b21c502065238a8280e30bfc0f240319cee3624083401f823a3aba00ec6430ec100260ff88fa800b0f6c1e98009233e007c002801d00121d4409081b30ad633e41aa82010dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x49f203dc06500ee007c07980e7200202042b5826f0dca20e4403808500f602e406284231e4e087c1db40b981ce0bc40be87010a324b04803814b198a0e6c38d865481031c041ae80b917a101ee3728839100e13fc137870104a601ec2eb8279018a17ec600842318aa46c203dc0810296021c204839a807b09e40a589bd23220e6a00fc07700ca183c00f86fd007a01ec1ea80d71b0a0d6c18591f104ce18345e1835881af01dc06b803c818b27044e288c112fe270c2ce8258807b019400f80770c1e00f46c2856b06b647c4033826107aa03143e18359083e099c1b3853f21421b7417540c586b647c437e851906ae075c691406786b61bf413788792002448201ec60f0dca00f42b582610f86107c2118edd059500f600f80650dfa1b9413792e105e221e40be88390556201c2b582cb08463c9c10f82b5008e01245b88d28803f01dc0888d85007a3b7429f90a10a3a019c195801907aa007a01ec41f007a01dc03d80c4822301dc01e80d780f615ac03280d71dba0f5407040d78dca20e4403860f083e4af470b8f27043e035c21d8c7f07aa2ebc07040d78676035a070c6e501470a1437288430fd2162c070407b86761c04137887905622bac19580491b0a47ca01ec077000600f46c2856b00f61a5c307826109c22d6c051841f1dba03362eb876a81471b946668f5506de253a03dc70104de21e419583d505fe094c6f0403d807a15ac00184ff0dca183c130807b083e3b742eb8279050a31bc5ac85f918ee18641b7895080f71b944248f550ffa0b844fc403d80ee1b94380826f0ad621e441c8807010a00f403d853e807b09bc11f8047007a0bcc157408580ca1c04137887900ee183c20f8e171e4e087c15a80471d0210ec8008c7f217610347878655113a1b1417b407b8a360c6419582c680ef0194307807b010a01dc37e8003233e0f7c1ae83f320660e7c11382670c1a052c6c240778c1e021403d806500061b9406680d3022201dc2b582610306028c0b840778c1e15ac10480f30dfa03ac03b411181ce03cc37e8003072a0a945b48de506ae0c5c8c1820105b6012456182b904ce28d43b184290ec10336042860f00f6019400186e50ad6044441c8807019a09840b884710147184c051894b128e25240558950819b01ec042856b1b0a1bf41378879019a01ec10481f88223361437e80030a322da476e81f91bca0d5c5e1804902221c4430641118cae0eea042c07b00ca04742b5808504f2000c372884319061fdc37288490ffa20e440382790222246c49f896322ae3c9a051c6e5045a249c491892512560dac3c0408580f60214032856b00060524079815110ea028c5e284290906346c258415181ce03cc28c8a9704ce052c0ab839b25e61022018c39d006233f4803414980061b9476e841f1072201c7938111927e08b448d40a38006028c43a8019178a099c6588111249e05a4420408580f6019408e856b000602140a480d30dca183c13081831086087c6418419124e24bc496892322da24aa0a4c06500f6021408e856b0006175c372860f04f2098441c8b59100e11c43078261043e0dbc20c8910810b04740a480d30006183c1308183043e02141c5815704d630e415c41498a32000c307853f083e09840b8411d80061c04137856b10f20c5c10481cf023a361429f875b13310336800899880f7019403d80cc81c327044e2897f118249c44e1407b800601ec55c83de80f7000c0a886e5051a000c307815101c201ec37e8b6907be1bf4329835d07e61d0c1cf891702920ae20a8c07b01ce03cc800856b171209bc07986fd0c1e000c0a88211080603ac1c542118dca0b2c21187c282a303cc108407b8c1e000c372807b02a215ac14641518dfa3b7470b83df06ba372c3068bc281c3183c130815080f7467c970860f00061b9441c883310861e3467587a901c229d433182a911ae01ec4a840e184de4b8437e887905e205f415586e501c215ac16540e180061b9441c88070846246c070893e859727044e589c5138631dc1e742ab9bce3b720c1c6e51072201c77b82cb129d03360328003019a073c2b586e510921ff40c1815182e205441e041cf81ce03cc001860f04de15ac8008209133249ac00b90bb198a09545ea811c819b019400180cd039e15ac372828d850a19640a8c6e51072201c0b88ef702a2108c48e4285872227e20e7c6e50ad63b7420f884902e21ff40c1c1cf1115033630780030ad60824066811d050a0aaa08ec2790bae000c380826f10f204cc13f837d056a0ac40238049064a101c8008d29133249ac26d90bb011a060c48d893f023a08b41468b6b179a37ec5cc40cd8e02000c3078b69019902162b5860f04c2000c1c5826b02e2107c0ab82b9068e021422e87608423146410890bb07bd0aae104853e84a7146c18c41718dca10547aa892a82a308b43098c011281033613787010c1e000c1ef835d219e43ec1e180cd02a2372c5bd843a82a325d40a8848a82231464541406587ba0192036c6fd04de0ca432a406581de15ac001860f022201b437e82ab071219640328b6904a605c410489e50b3a1002032c0ef1b0a183c03282e523e209841008a668557000c2b5860f070a104c15584038dca082432c8426870b183c1c2856b0dca196420184278722222a201c56b00ed0e464f789c92266279203bc26f1712) (ReplayFast.packedGroup 6 0x2b9c1378ca90ca1073e0e781d38dd224fa0e7c9b7137a05fe275817e838f0a2414f8bcb14ca3d4c6fb8bd305b22bda0d6cf5722e9060e2d18182833f0b0460c41938e56471431041838bce3bcc84340979d16025a074cc8b01d106060068015024a148c1ba931482ff197403641718c42188c01d85dc82c709dc52f816682af10ac21991f082a31b9c3748942825f13dc7ce401b825e0f640a8812f00361b941e9891b11f61c1c4be82a1053609d20a8c01b11f6079c48d41498d2e05220a5c273072649ba0a4c4e11855050e1ea88ea825f04bc00d866711f504ee42e8d78825f24fc00d9181045223ea096c9d701ba235208ec15d1539032e45188ff0146240205cc7310fa5029655e839880c30d8448a401f8b721204553401b803e000c05c801b13420184065811d1352143405291bd1be226dc0228659084a4622052c01b014a268208ecdb70cee39c423c84250882196433189b701c226ea065c0610036268405c89bd019626dc33f80d71ce211e432c84250881032e05c801b13420184052826f0eae115406580d7a1b226a2065d2611ce216dc24490f51b0e1f52052c0cb1375018600f8577003702e42b480b9003e006c1ae80610dfa2b4c1f983d51f820e7c9238a2d19ce0f42030c01b134a1b944de86ef00c226dc052867f01ae26f433f86ef000621d42cd870d10ae204423940a580360474030c003003e0d74307870104de433c87d82d125c60fc451786dd0a7e0f5494d835e803702e400f80030c1e029400d86fd15a604b467c902b011a13f4097813b1f3a018c03083de8277265c2c589b6825b02944d289b70dca26ec93c8a0c803726944db86f30dca26f433f801b01af04b44d4401b800604ec4de867f0de625f430781c70035029600f897d134a02e413780d715a60ebc567808d0bf6050c05289bb0d12245c45c40a59352144c05c8acf075e2b4c046897d029246cc331814b117a058c37288430b661f0c3f4859b083e16242fa84790149052e5698acf23660ebc032808c829326a4289897d0dca265c0a48bc1117905264d4847d12fa0f74552891a8287146453d85bb106a164c33b8ea707c20574923847921f219bc1a68f59103d035e00f870105a209bc00189a501721b9430789bd0276035c4d485a70a26326c4cb87d504120d7c19d8255006e07e209dc9bd0dde1b944dd867b076636d423c859b0b4e1dc2097cad30dfa14640d683971bd901960308f9c8037246c1ee801b0cb2366427b8064823b26dc4de89a513761a5c08e825b137626dc33f89a5017214640978997260e117439e412f8cfe17e47bd411d9352169c22484b681af09bc3808519019a10241898d2c819b424c1cd924708c902e605c89a101ae04ba05cc0d7003e000c30780cd01720d7408e83f300620f5c4ae8399030205fa05cc0cd01ae26dc05c811d0c8233e432c80030ea202342c5899718ae09c420b8d02823b035c4db89bd0dda26bc372867f023a36d41d98b7f135104762cf86590dda17e4372883310423d5430c8db51aba20443fd86830d0a3b846d581a909da11846ab86371ad60a0a088c19f12e90366211869f107d035e37280d7106620143eb8003127e102c4d040d7817209bc28b80cd08aa035c1ae90cf21f60fbc1f881251586245c6f1802d15d5035e05c80cd003e000c28b80d701b1038613784550c823e6c3448cf9122e124c35e80af15d5036649f85fb12fa094448d40d7a61e08fc19640cd937626bc00f800304fe21fc49f84eb0cc61b944108f5b1dd634ec3fd92a70602076c0e98143074a348205cc01f0af10196401880e803f007c4d080b9084a0192062c5f90cb209a205cc003127d028e2858bf8810b13ac687408182421c0c1378844807b00f46c8407b8066012a03bc50b20e6080a036c67d1eb5019e28586f30e95019637290bf06de3b7a029c6ad007b459450640318dfa0b5a00fc56f003e039c079807700ca1b9401e80530ad6019c01886fd19f20f5418582670032055c29e875f00da0bd425984b118ae11e47d683fb069a43042cd89a5135226dc37985130bf6397a036c33b057100c603b8067003e00f4029856b01ce03cc032803104f21b944db88431906436c4de4031867637941ea851900062a5c11a826700620abc36b875d043a0e6c162840880cf01dc00f803d00a6034c03280030c1e019c37e82610306087c691833300da005c0ab82b907aa183c13087c3083e0b4c53784cd10da06fc6a7850480db03cc001876323e2099c15a875d0741019e03b801f007a014c2b580e701e60194307869704c213841ea80cd152e379411a826706ce00c4174813a80a715ac03b806500ce007c01e806d07aa1b9405183d50dfa039c28c865325822fac06c845d02ae14f47d687f5069a000c19d80d304fe1b94419884919d61d9c49f8371043e0bec17b838d00aa0a2c7e0846f03260654029867705da3a5a036c56b07aa1b94001883319d60cec07380d3127e038428c92c108f20ecc8268677168a0aec22f821f05ee0a2c35c40678c1e00f43728261147e1f0c41c84230e5e272435689ca807b007c03b826f0102007c073807b00ee03cc800856b04de00f4033927d04de0bc419c87b908a201b201ec065003e039c03d83170ad61b944218c8304de052c01e89bd073619ec1f089fb1af2279a03dc077003e09bc03d80818676)) (q (ReplayFast.packedGroup 6 0x2764285813306fa04b400589f280e704440528049026a01cc4d0807713ca2724044c50b22d101de07f89a480e7022403989b680171124379862f00ee20cc06f80d50c0217fc3f1800b148215243a985a9021901ce0f88187026609fc2f1837d134a0ed4224865d0f461dbc0398bba826b030402240ff932e11246fa40c181820f7a022c111014a01244dd89b7134a418402280fe8147139c23a40458bc601140f88089030e04cc13f837d076a26f422487a30cfa1dbc0398697177901164d080a3117900064cb891b117a04040228000822302942bb4089a55a31b404440a583ce01240528065252234f445381930aaa00644d2891b136e265c22480cb01da26f445e823100ae0f7c50788330fc615144d48c15219103362f68df281971bf45698d24814b24fc02481e7014a1c04137912515ce180c4788e190412448433b821f048e3c3491d90bb069a034c2b7897d06e2246c3cf879b058220743d483bd0ce60f8406681dc814b01242b780491376079c4d280cb0dfa0b4448d86e9014a0f5c4be8351022226dc37981af03ba26a42fe82c10a2641b2088c42f050212cc87b8110814b01240f389b7134a1bf445e8135132e09b44d480a512fa19e42fe8190827300c41ef4135885e0a040a640ff936e26f44dd80ff132d032e13f837d134a26f44dd891b136e405c32e867d0dd22bb46da8839036e204c40e80ca825b0a0464a40ff8cba19f40d340f39ec24672000c0570002356456090ef057103a657881471461038e49689e7140a263c224819e81c316747b840cb898e4504065877d1b91032e1739141057a0fa2060c6fd018102060408ae6812f229c4d38c848103091c0404089a38a12aa040c26f0eae47c46108ce480cb1c047a281f9011101264d7893f039e0124040806504fe025c2e5897713763e6c20d40978092073c04086fd00ca09fc4dd8cf90ca6467c22e8977123626944db8225089215c437e827f0a3208740b381c717960bc45eb828f011a02b45324081810224fa044c7011e8a2b9c478803b25310206032804904fe09440f380ed12ee22f404087030a3e04842b589a10bd6265c044844f06ba0f7a040c04904a2079c076827f117a26f41d686e906fa26947f18997010226dc3808f4515ce23c40ab809681031ba44de89a50dde11242d188210bd236d46ae87e103b20744186868319fe14542a54065927e073c024808104fe26ec67c919f12ee246c4d489b7044a032c3208751157202344be856b13420384297899709f60192070d3170fba117a065c6e9134a16742898cff0fc21fac6c7815d019625f41a885fd0f01032e1ae83f312ba00c2040c93f04a2079c0768081135222f44d0850d17f1031e019893c81133d14573843302ae31841274081809209fc063825103ce03b402486e904fe15e44de89a51fc6265c2178dcf1e8a344422d827f1b9e34442178377015242840798d972216012c4374049927e012404088fb04a20224065851f0b9603846c690ca819709442b880898dfa006c04485cb01c239e486088751f1a1e4c77681351366049407440898dfa079c948818d0aaa229c6d78153003207ec39940818dd201240e7801b0102243448480ed1146022447f80cb0e06147c071835d224e3c3409c40e391c21ba447582c110862fe44d888170d9e057457a86748113073c48680490112031e2b589768113006c48480ed121e24042d18fe311fa10bc7a28edd0af2242c079874100e9020602481e701c615c4128857b010203b4453851f0e0602241ae9237040a05c4761826b0c0a04b4652859702f602f46728047229e031c1a4833f03fa03fa096ce7b18ae48ac6e0408981da1ba40c08227108620cc6418ceb0302229c076851f0e06022436680bd025a087c1a688d90532276a044c1210022091c02380c725e60224946412d914e147c38186cd017a3aa400c821f069a188420683711da645440964227914e269c54b41f984de23c208bc3230245038e02481e70a32038c12892910aaa229c8f8801924a23c3408b812510a241dc94585c92456075e48b86ba81c701240f3818d0dd2073c07180ed0aaa229c0a9841f03ad07964cb84e51b55075e48d89971f0a22f2071c6e91412038c4f3418d8a3210bc2bc914d1dba09240a980f303ad038e51f8d0e809324fc47d89a9044e079c12888a719f21ba40c6857b03ca15c432087511a0e02346bd821f048e012407f80d301c600647549177069a1e720f2c571157209c20c6c8a7233e1bf4948855518fe00648f886e30bee094c12c8763031a0cbc0fc81e484b31ba44db89a507321e041a8897c84a71bf43208751024a245c22c839f0d76407c83b4251839e26ea114d1691395089e47d81cf044e079c4dd8229137908fe5519202845326a4374882110aa1fec45380ed0b3e439c4cb89a718f247c400c8119077608a42b8931507c2357438983bf0d96310c5fc88d4845331e43b1876c844f073c4dd801b136603b445e89bd1352167c374911710fd073e4d781cf0cd209fc35184eb06860024113421d8a320872113ca1d1dd5073e0e789ae843b441488e41cf839e23ea108d1670c4107e6077925912ea47c465341d7890601d201ec65d0079073e0e786fd03ce075c49f81f90cba26da0fcc9b70dd220f2060c35d07e603020f3c01b1365073e00d89b3039e076e38081d78c06) (q (ReplayFast.packedGroup 6 0x2e4ed89cf13a2169c11f4009801200041bc80090002079c00580030036007c07886cc803f29448f586248037000c56e8a511125002e00081e7001218d40728db08013079c000835506f608f4126801b00160f4c00280030012007c2b789a1093e3b241058ee50c42107c66e92c1126d00f60c588c4803f0f64604400983ce00041aa8003032600141bd83d907a645fc34b8343001223ec27081490cd2038a005c577003600041aa81e706f6093411e83d3000a0f64001897524b210bc8e2801f093e002c923839b2486073484b400b86aa000c1bd83d3000a127c87780511236002c01e90070bde23ec30e88bc807b48fc24f90ef22fe04dc92088b50be60a44039400b8d823cb42f9800b1201007e8778051043e0d0c00f8f2d105e020c04585030012029200fc91b001226ec47e88a312160114260865d1421006e00081e7000a15e42b8835506f6093411e83d3000631fc92c80cb02323272000c00107ba03cc029856d00a603cc4d2801f0002042c4d0850b00362b4c56780a1075e26a404681f5007a46cc03185f5095e12cc2cd8479083e160a00dc9a5003e042c4d0850b137a00f400d80f31366180c0008621083e2b9c12589eb0dde1c0463c815701d224d408c89a9073e169c7f883e1017100f68b48996803f014c079856d007a03cc4db8001003626cc4d284490de6042c4d0850b003e198406d88bd11c6107c06e92690fa61f7c2a481090186087c3da8142803f024402980f3021626844db89a50de61124000801f0dfa2b4c8158cf9066a02340fa88b90bfa157433b89970c66380c8af401f8122014c4d2810b134226dc3798449000226f41ea801f0146265c2108cef1a2611d2051c6f3134243d42cd8a4101461f9200fc9bd136e1bcc00f899722be1f64051c8131b31007e02980f303da000427b861503ea26f44db86f3029e17bc1cd8d99102a1f9c8ef89a9154e007c08b8dc6812300f4079810b134226dc4d28449003626cc00089bb0cba036c4f5841f01fe26f437e80910146265a07fc65d01fd042e029856f01e503fe33e850b08921bcc66f8cef08ea1f643e985ab09de1f2c4098c830fbe11dc085905f2106152206dc6270c42092c095405380020f7402940cb81960432029c053000227ac0f340538002009c029408f8b363dc2029c57103ce0004029860320ca1884301808e80a700040138001007a079c07980530ae1032e519814f04ee26aa048c42b02ae10cc06d40538122032c2aa8c63003247c43b185870232113c06186fd07aa043402980fe821b056c5f4802324120e6a07fcc531e8e06e48238e6c81e700f44bb40d58dba181406a40e993d6006412588be81b7006408c8879245a0e7a06ac70323e232dc00c405393d615540658019024a014c11082768197092c21a86268183181c11d862481231b748328c7e807b0004013803c81130f9c087406186560bda029c70300c100f6000803d0972079a01ec9bb000200f40f38241007e2694313841f009245144eb40499342337c3ec8813141900f6024856f0ae200040f3803f048201246e78a3f007a279c4a389e50cba1ba441d403d937600040f3803f136e014c024800103ce00f437e82411b9e27ac88385550c4e1d8c36f843504023aa408c887925160fcc8fa83dd1a4607f49818510807b00f44fe40538002079c01f805313ce251c4f089e50dd205fa029c9bb0e12012400081e70482373c51f803f011227e44a789c916de014a044c183135d014e3748f70809300040f38049007e26dc4d289bb132e197427380528093079c024857680cb3474371404980020904021c42f0c4d000602480910ade2684000856d134a02244cb4001800201240218065012215b44d2856f1342142c0f881e7025a452c454841f0c42189c7458ea8814b1a5c2708149184e119c6144091800225da021c0010092333c024806515a61bf40008043233e33e48158977011a15bc27e81f5192a058c09c4077a2be10840484043809201940f3800112ee010c05083df06ba0fcc01885e50455010e000804903ce01944bb8043117a246c4cb8057137600244d2834309ce01dc8128c6d16062c1c2248669121501de5828f7d21de189a021c6fd07be318c1f98de900623f0418f804280cb000402489770ada01dc03281e680ef012400089770ada000402481e700ee25da040cd95247e178203bc9a5137a1d542b7906113420db449f404382c6010c107839c80e72384451890b008a382458c89b8808b228c02b88fc801721a4451890b11fa112402b80e88003079c005808100161c0c024800115a615a472a8abd1b6e032c1fc856d12fa19dc4dd891b136e268402289970cba139c210893f10fe036c3da8c030fb21f3c39784a105ba1aca022c5c1236609c48fb8ea503e6067408d84ae8003079c022800b009203b42b48c090ada0002022c049001615b4024800b137626dc4de891b0a82178c2b49061134219f4376865d107221240368db515da1cbc3ed84ef09c624fc43f81b70d5e036c19380f28017079c024800b019601940f3800b014a012407685771b7a2684022894701122502022d061134203b4764804512462704464842100ae037442490d50ed21f6c23c815d0b2e04f2022c9a1202e41841b6400b83ce076c49f8111014a0124830804500e6279c4ec850b018208a40f88a0513ce) (ReplayFast.packedGroup 6 0x17042df85ed116902267a28ae7007e15a401d860308723b248a98d11184a0222032c8c11192026c466403f801613dc01f8c95234a159487a403f81da02e400590f515ce3c0427b80e3025a00fc0348d590262346c008843309aa3f7c247806519a200cc2bb80eb03c618545b3846e81d7002c87a80b915ce13dc01f813101c604b426a806900220494247403f807e01e2071c0b9001613dc87a8ae7095e135445a40b9801643d427b831b095e232c5c2840f267205a426a861f0076334401987d5197e22d4177920924360f7c5b3837916f1002e2f986c101621ae445b85ef01c6000401b81f103da05642b7856d1ab6023474f84db0d16135c02f89b7095e3b241778591247e002c00186e7134a0db405c40e381c600dc31186df0c0a181c11b837a81c717cc35c812701d617cc01b81ed03ea07c40ac856d029e15bc07181391b7a01ca09cc0e301f700fc03940e381c61e5403940e392da2b9c79886c11ca2390c3138311251a3b24091841f0e4e03ec07188a90015049e2f9848c824b00cc1ef40eb8be61e9401b40cf8c0a189205cc94112a6304c4a44091849a01ca03dc1411c26289a03cc3d900e501962db85f4808707d401b40398ada00da019c3d307ae01cc0488079267200e41ea83d30086042c0b4848100f6049c5b480eb017200cc01d8481024a232c25984df0b36019406785cd0ae101ee106812080f30f54021803907a6042c03c84f300f6146488280751a8a107c0678137936e03c607881358cb226ca048c03907aa0f4c021810b070e21d403c807ba0ea01ec25840438086432404b404387aa00e411c8121048e149463c8039048e44dc04b817b0b2e0f442408090807300e4021817b117d010e01c800107a62e3c31186270dba010c2cb91290d71010e6fe902e807300e41e9807280730f5402183d70072081c3a18c5700f3130c360403980860f5401c83d7109604d419f83371082315c2798179026e16546d68078826b00e402186bb0d8204d409b927f18ad04de0bc90df1a8904d627d8cbd064216540bc8c56826312bc420812d814e47f2078c7c3136501964218c831b561fda021c03907a6120424183870b1e049c021800f06c6443c03280f10396075a093c3870db60f44048c1cb122e033c07886ba808700e41e983870b1e0f5c2418481012204fc06785bd039607242e68b3b07a201941b28127008610c4591802f0257056c01b40438b9a1b7c22b8042824f120c36084a302a615c2067cbf5122e4bba048d0cd07a60e1c99c848309020f541eb86e3226e049424088b5094630242cd84832136033c0a98090824b17441038bf4812322d426f8090819f163c24085b7203a173445a891709f61aec091811b0566011c2bd4039879600e2048c8491b561f6c4ce89e120d627da01cc3d500720484164821b0432004c7fe8481024e4ce409280cf07a63e1c27b92610b7a1f546ea903d02de245c05384b31c5e49ac20281310122097c43888e6824b174462b8da30d71033e1ea80390906049c0908481024a1b0435c88b50cee086c10c800f07aa3ff40958dc50bbe029c5e380cf096504ae2cd85cd07a64484375909b1b6a26f2092c3d507ae00e4241812702420b2410d8ffd090213ec25284a318ae17341e9812517021adc2b885791dba49f4039412582420b2410d82190026003c7fe8dd5024a1aea093c3d3070d04960d184df0772166c99c8f351c7e17341e986e30682049407e82630e09049676e80b9024a2b8c0c489b906120dfc8a48282824b20846d587e11186231c52088ce82430b34897905280730f541eb83cb1b5a165c28c803907da210201cc3cb0b2e146436c83c70071046e2b58036823300044af4117826600da04fc6ef0b46142c37390b90406343c4248db51aba06a404f87e7097a0c34856854682270d3c21080ba80a7328c2fa403780a600da088c093012a2eaa087c3f306ba2202086c4491191042e00b801104a9042623e8c5e810717f433f8082820707ac07fc5bb147a0c84390408385820d4c04140f982c2110c07c80ff15620a545f340ff85460a5c53440f998562a2414e8bda81e7331c31140f189ba1c6c91540678d8232bc31140498ff21dd40ef40438c961f2444e87610bda06fa01fc2410c4e00fc88385f700860f743ca8003004e107c16a89b700ce269420f804880cf33044ec895113ce0d4403340ef808615c2074c0010621039632e89ba81c714242cb922281b711244d240d58de20f945a440cb8dd22082029c00300a5030e29e810281731b940a840a58702216a051c57d0bad024696b8091129a471c4884091921225344944089930229c2041c3e5058501ce00091ca80cb44dc1e84063800200148e5405380020eaa028c0f901de00da022c3d7059d00de0009130803f3eb4862401b8106392a004c6e9241d000600d8009000206c40f3401b80121c0c2a0800100060da41be81e707b2006c00f813307b609141218ecf0366048410983d31a12001448d80892486068c6b8834502261d643d383b0803f000400481e7008a006c0018037003d0116000800903ce006c1e980050e06189c0c088bf024e1d3200fc23d01aa111a00dc35500060dec11e824d01aa1772004c0090e02079c301800106aa2b9c7a2803b047a24d40028f0d1e263364208874900ca0f4c011814b0aed002600083db0011)))) (q (q (ReplayFast.packedGroup 6 0x16ec87a805b02da00b2008c00d00423254044800d0042325401b856d005e16ec00a80230db21bf438b8591254a3c0c00840238042325401b856d005e00ec2dd872101fe0234057800107fa432444140158042325401d86d700ed004623c856d0cee056c057812300fa1884032400d806e16ec51e86d90b221b5c0108c95007600348e783d7116600440058ef900fa120c0318ce50c4900462dd8723147a1b6495281c3004200341eb8e65063a0be453d8f1b030e15bc0998efd1b6e3c0c2c892ad000a325438485e30afa00541ee89b7002243d41308bfd11ca219403d803d02220122008d12908f2137c8628bfb02160044012834500a6008c0498307007e307a029cba5060e2bba012c91d1f1224a200aca3d0db2066c952400d804200bc2b785bb0e4629ec51e86d9254a070c6db8f030b224ab40028c950e1215f40388e6502fa3c6c18e800d002a01e40298025094a3d22012c5e307be0b5486289b7092243d41308bfd11ca219401e87f30e7e01ec0888e8500ba00945aa407b85262c8203cc071116600842dd8a3d0db2164436b8c95001601f431040718b7600bc010872314f628f436c92a5038636dc7818591192a0fd46a780af02b500f62d885af088a1324635403b8b76132c268833c805f00f40108c950b7601c487a84f100ee1b64952802f0e46070c1e28106805f008464a80710b7643d427880770db216448948005050200f411791971cfe00ec18f807b147200bc03c407b8ade406c03cc2af00e501de07f869b147901c601e8021192a01dc51e84d100e22ada03bcc950b761b642c8800500d701ac8624071804216ec39080ff147a070c5d1869a80d7057c2b78104807b00f436c8199254900f62dd8721007a070c0b9800105f900f62dd8a3d004203fc64a84d100b60782010c001004200f4038803d00d60082038c1bd000a16ec51e86d90b224a941c383fd011600dc1c3858103e221aa035c68f00872dd401b403d804216ec39087230db21a3c34892a500864172010c03d0042010c2dd87230e421b6495281b90b22048c72a8f0308f219dc032c261014a26dc4b98969141a2afc4b2403f836a13142a1919c8043010c0de803f0b760194010832109ae0ff482081f7000a0564598807280cb00dc6db803d0ade0992029c4a31bbd00fe2dd80b100a600fc1ea8f2e807f02c42dd87210e461b6418a859109ae00fa029caab025100f62dd803d0b2a16440dc86d90e42013e1e282fc807b16ec01e8a3d0e461b649528037009e0f142e9404f83e2001404583f524ea005424480fb07bd00f600584d7007a1a6a01fc5bb20ba008431d92a4807b135c07f80050db24a9401e83dd07aa49d400a80fb091100f626b80ff0db24a9436b86db063e002c8109113000a16ec0cb83df219200fc01e91290c4100fe06385850c4900f600285bb096610cc0ff9135047201ca01dc5bb21ea1a6a01ac03301ed00be28c85931dba441484e402d8f6e1e5c2bb81330b7613d455b802d03861c8c7cd86b70346002c21b85e30be601cc13f89b717f60f7c16a81351866308c0388bb8805b02dc736402396222c5c3188afa80232fdc62d8631189d002e0168023007e00bc2c885bb004600fc017802d0b2216e42de800b006a0054008855525821b341e983d5019a344201ac023005a00fc01785910bda008c01f802f005a16442dc88b515ce3d1401d809b087100b6847802c8017002c076402f8a323b22005c023007e1d1c1eb800b192a16ec27a8ab51bb900b601f800b22c243142fa402999ca01ca011c0370ade15b401186d70c42488c20f8080804700bc01f856f1d92008c371807306e6188a011c0790ada00fc2b78ec9005e008c005862119ba000c3118029087200d480d815b007a090420f821f0dc60d3403c803f001617d426f802d00ee02ec4d0403d8e420324371403580f20f5c0768ab5257500be2b7802300f200fc3038603005e1b3401a85ad07ba03b41ed871d0d22093c73f8001166100d6011800b009e00d401e404f807e1b7c2b7802f1cc2180c2b6872b01a615bc01f856d0046488c3b084df134214c43ec87cf135238044cb403d8ade00fc01786cd0dbe3984301856d0e56088c011800b136e01ac0c5803d119a2304086847d0842312a017c02f229e02443134035a11a056a017c00d0c0a15bc03c803f0016473401a802f07ae03b40d08ab5030900be301803f007626dc01a86050ade47342b6872b0446181c011800b02b64234074849f00f6228c46688c1021a1984084402d936a0192014d2450c45008e01f80530046188c31386df0dae00bc2b78e608047014c01f800b043e32bc011802d243e1aec360867709be13f40278003048200a493e856d0ade000404c8077017227044df828712c102e69118001017225ac08989d0817311f45798c8708961fbc2fb87cf0c42107c8c24077929225044888945128e11f403b40998d82137c01f92230132233446288c11c0a232204cc00100f20f5c076800713421b5c108405380f2002c15f80530c4d020645489a080f301e42f686b90d82137404085c3122d020603c85ed0d820cfc35c80810b8e3a7a040c8a70d820cec09086b909ba000c04c80ed116a07140e58ae71e8a0a9c70e83df14d60f4203cc0790101022627e8e9e810302240398005010217b4360409b8ade00da044c0270112) (ReplayFast.packedGroup 6 0x25c16681748067006c003917a8037001c01d808b0d2246dc1fa86fb0e461764019801a8077013401f80b5007500fe62b8007233e26dc0028e9f1a9e47bc7108b930e3a00fc027404d800e315c8cf8005015e3a7c6a791ef1c421c744db804f172600fe43a81dc80770adc0314015802a265a013c95f12fa012401d8027233e26dc031827f0d46246c1a88005213617f4160803f00a2013201fc9b3045a17f401f89a900be20148c3405f845a0b041a8878b0f5a206c81b82df03aa492c8c78ad9012a05941f18d62807f08b41a8851913261eb440d81d50c7a2b6201dc97d004e467c4db85fd000a00640289061007624cc488923d00e100ee00c891b233e26dc002906100a200fa013c027233e26dc06d919f00be018c25c803b134a25f44af83dd1366467c4db8659000a426c19d85fd000e0d4c48c808d1272251400a8781023e3de44a089a9006e107c284875f011102364d9919f136e19642fe80052136023436a841d0fce203c31b83830a9102364d9919f136e19642fe835312320f7419d80070a12144c4d48037135e268400a89970ebe0234044c089046a054a046c41f0abe185a044c7ff0a7d01861a8834f12a900ee031919f040e09f410b8215000a023489d803b0db2018403180891366467c4db865900be17e412b8007221a107c51d8801101a036c31b406187be467c103827d002e004c34c8c7d0676018436084a90a7e08bc15c403b80c602244d9919f136e023432c820704fa085c10a913b00be001484d8257007619dc93c816a811b018c103919f04fa02240288d090a1226cc8cf89b70cb20232044d19f114e34e2012c5cb1351008e0f28926800f001c04484f7006e15bc028902b004a04bc01180a70fa9023679289a08113265c00389a9001626cc04486770d1226dc23e91c31036201441f4089800e26a423e919f136e002c4d98cf71f11020e7b189a4810336ac4d7407d8a3226a203dcedd135101e62c889a880ef401c4d4407186a60132035c3dd006e00044d983d70ade26840358b67123608b44be8351084a2b2c925406b806e15bc4d089b3000e035a033cc990cd636d2032d01d1351017600389a880b70f64020403f8bfa00fa028c0490dfa257c1a7804f000e1bec91186f9136e00148308f78809f1bec2b84049800a24fa022c72109ba1c7a020c4b900e500ee35d871f21621c72014c053011a3a7c35d83130e3d00860e283d0803f10b406740198236007c014800b000a155401d85190af2011476e843500423aa40798018807700ec360801f001647cc05786bb0d1219dc01480410c461b7415c89b701f2012437989008083002c01d86c1003e47cc05786bb0d221a2401480531aa615540318ce50af201143548b30807700a40058041007615e4022c5550ec6181c310853b0c450106028805b003e010402281a0808301040538f510c4d01160058029003e014c2aa8489037622dc02d803b00ba01141eb819b038202fc095910d00ce02b421a8a77009e15e202ec5190b2e28ac76e819b26d207ec89e85788077001400f85550052014c244803b0a32165c76e802107be0f2421a9127017900ee00f800b0052014c0dd86b90d1200ec4db405b805200ac029c68f0f323972027cea9067e007c005800503761ae448b804f03d20f7a027cea902ea3a7a00fc0050d02318c00f83de80531b5c70c80290df226dc37d800b007726bc4d281dd007626a2014c6d70aaa188c3108e19000a00a4010c14500410126482890111fa384c3b989068087002c6318578802300444d98037008601242b7856b000a26bc1e9800116ce26f44d28d7924222152024c1770023004449f83d90232246c00289bd00922b9c1e989b7010625f2024c119123600144de800107a60ffc5b3897d22fe0d4c7b982c1142d010e13f8072802309fc0084035806a389201fc351022900f6847801c8077167463d85130de611243f640358f6604ea017c24100e500b68dd823313d100ae79d852c804b171c3bb91a480473a7c046871f06261afa010c74707bd007e019857f015210bc00e868d1f4e01d200ec0351949005632c80d8802300041d3400d8dd22122003c09b003a00346dd86950b760c0c1d78007254a070c0084007800e0014830801d079a00540068dbb0cee16ec18183af0df23e6c28f801f07aa1fd4198857716ea028464a82fd09be070c2ca84a52252221451384631eb626ea00fc01d001a36ec34a85bb06060ebc00f8743002346cc008401f800e00141ef401d801a0ebc2dd8ab706061be40038ded004500460218c94800f00540068dbb0d2a16ec18183af0df2473c1a5810307ae001c3708591254a09748948185011a46cc76e838f015e42dc6aa9212800f005400686f907ae0d2c2dd8011003a0a042528006803b0044006834b0df2007a008c00d0df20f5c2dd91cf0022165200ac5bb232e00140068dbb000200840618025005a0f3407e81010056146400a801c805b00940108001001a2acc1a580150a3215da012c021000216ec8cb8005001a1be47538595020205cc0c24021800216ec00683030df200842ca80238386013a010c155192a15bc00080150a12034c31789a0802b00140068dbb0d2a16ec18186f9254a070c17e91b31d6e01aa008c001030900360068021192a00ec00880870d3600443a180370ade00140108c950076)) (q (ReplayFast.packedGroup 6 0x27344e08d0f1389000e00689bb0006005c0028015262e006c4d04017800a418400a88490fb61c1c3d0893f262e26844be835108be000410f895f002e14cc7bc841f136e294c0194017800a24fc4d0850b0a1a005c4d24003802a268437389bd117a19ec001893f1042215400c8025002a4c5c00dc3d50055000e4de867b13421b9c00188fb00360f5448d86690359006e33d897d2542046200cc0dd0dce21243ed8aed20be1b2c4db8533083e3d1400c89b2802b00041eb800d0046006c5b386e91376257c00a89bc8037003400d89ba804f0f7448d401b804601844be8051006e1ba441c878d1086205c00483dd123600440598e3105ce0b0447d815d07c226dc00d89b315ce025c10f82e300aa21340f481ef1499006e116806f15f10056378867b15d9003600d800b1366003c49f800d000e26f400a906100022d9c039895f0de22bb433b8873001626cc11683eb1235006e08c800f20c2268400389bd001a25f44d78117004e2694410885507ca0354338877b003605742cd8028801b268400a83d5001a45144d24015801e268400a891b008200ca012c00116cd0056007893f05aa268420f9061002a4c5c38387a1004a25f4015c00d01a10096012845e802b00544d0402781ea027a00ac425002a26ca012c21f045a189c4d9402387b624fa00bc6e900a225f470f802500ca04743904009800a24fc00485e3000e13fc01c899709d2008c08d8005004e0ee437480cb10921fec41587f1002e2a04358865d0cc619dc4db89b30df2180c325864d198a4144015803b08fa31ec60d82c1124500ae08d8cc500fa00ac03c4017804e00244cb86e910861ea481c87cf0046046c01c8001134a03848ca8f7100fa166c2d285a112be01e403b847902ba3ab493689b105b20f8c00b4023800a24fc013800520c200242f187090072001c51f89971342210c3d488330fae20e43e79159084246547b890bf24d220942508cdf115206ac049859b01be11e423d85b50a121fcc011873f02ba4bb402c4009800e26ec00489af006226cc002909b132e017423e884307661fa433b86791b6e26dc7cc859b010500c64cb83dd00ba001401889b7008a00ee3018839005e1f3c312841f09ce4612018c05d08fa001401386791efe207481c883911561b1c0d24009935e246c024805d004e0b0481c8009103a0f840188c8f132d00c633b867900961c7a013c03b00ba26bc01c803b00ba25f40028cb507ae011442487db0fa21d9c4cb800d000e246c4d288bd00ae127423c803d00fa00c45748026807b268498b8ef4806321243fe8030807700ec45e83d712f900ee65a803d008a00e448d88490fa200ec4cb4045800a074a01ec005127e26bc37488490fb6265c04d8045009d00ee23e849c806300c45c64039800e26ea018c8490fa2034c03e853f083e28fc7c1849b031e11e4468808f00f1007637487070f42000402940198dca2bb436590f2801b0f5c01c800112be018c1b4811b262e018c1a7800106d2046c01b80731236003400c8ceb06e2087c11689b312da2b9c313862306221b7c36b80471cc10036006800700c60da44de86f1135e246c039811b13420d3c374801d0a1a167c033401d80c60d3c00683690dd2006c4198ceb06e208b44d98097007a0074013400d9376000448d8031137a018c45e895f0dd20da441c872f1086320c0068767106633ac351811b069e0ea498b8371043e08b44d9803b15ce0c9c16e89b7032a421c03f805e80772b9c4db867d007500c64af891b00c60d3c45e811b134200c40228bf88063046c4d080dd0dd2006c012807908f2210c419881719d63dfc1b889b7043e08b4018406387a624fa02fc9bb01ca074c036405386e200441a788e6809f34c44d0404b8df226da007c003001d011628689a0807f26f43a2895e807719743574033884a26ca018cae7136500ae2cd903a8053164c4d440278b2e26a2011c5991351008624189a8803b05ec4d4401b8a3e26a200cc6e91065005e0088d48802b001c07640139db2373c0738ce4801f004447d4007800e0004013400787aa001c00786d90df6013c0098015060a15e2009c00f0df6006c8cf801308ba1d8400ac00f000e107c8cf89b7009e0064078401380363462007c00700360f5c8cf8005236e003c36f806300a61b0419f80131ab20ab43119369006217447ce859b213626cc4db893f018a008a009c01b00a61b04015806300361b0419f919f0026003c370846906ca0d8c1eb82b5002a04ac6a38028802b00141d180192035003e031801b001e0c3c02986c1067e245c01883f70041003e03188a700361b0403191b7000e467c19f80310926003c4db89b3135e00544d2400f801e006c1eb8069000a005c00e84ae80631c7439083f71d3d004e00d919f0dfa33e41f9835d2186011459d86c1122e00cc00980311ffa25740b3858d021d00ce37e83f3008a006c8618b3b0d82245c67c919f04ee00c200dc0010036467c01991b7089a0d8c01d83f70e6a257201dd19f04f61a648f280288067006c002919f18fa0f54003804f00320f5c818820704fa1a64007801700960074019800722f63ddc01f40339366467c4db8007009e1bec36c8c5718da385c32c853f045e141435b82b880370f5400d8005233e26dc019803b13661964026c93f12c6246a01fd19f026d00ee0438063114e) (q (ReplayFast.packedGroup 4 0x3a002c009000a26ba004c5e30002001c001811b00160024007c3d9005e03ba004c0091399002e24880091379001e00780010006001c4cb86810006004400589bb127e1ba404d80030236269405589ae802300444de80010006001c4cb842f127e046c03e807b00ba034c0778579043e439400e80750042004a008c00b002a26ea005c0070022265a003c93f0dd2000c08d89a50002124400489bd002e002c00340179376124400489bd002b24fc374800302362694042809b135d004600080030236010a003cfe3135d001604d80028003001c0118003000e0f5c002800116ce046c03589bd134a25f44d780350582009a003c003001e26cc003897d07aa246c49f801100fa00542fd8d9e802b26cc3728005001e000449f88330da21b4c01f40118006046c00289a5137a169c2898001005a26cc4af834f0dca019a003c003023600144d289bd00020ee45b3800712f622f2003c001000a0ee45b380030236003c4de802d006e26cc2b78003023626944d78d7910aa1eac49f926d02ba000c37280770b363572002c019002e26cc0028037003624fc16a80070dca26ec4d78663019613ac00887fb1056179c35a8f5b1e3216942d0809d0029006e2b780028033000c08d89a4802f001c00289b31376198c026401586023482006c0030236) (ReplayFast.packedGroup 2 0xc04d800707b200dc003800100b6002400080070006002c00f80050a7a03043b14005947e13fc007841f00220014384893f0dd2000c00690390f9e126c23c87710b360202008c0050e1224fc001811b2202028c5f1836f16ad003e31380008017001c01780008013001c00080030236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33684 : (runProg 6 (evenMask 217) (s33684,get4 s33684 0) p33684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h94 h96 h100 h108 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4461 u32 32) u60 60) u96 96) u124 124)
  have u67 := (R (R (R (R Z4462 u32 32) u60 60) u96 96) u124 124)
  have u5 := (R (R (R (R Z4463 u32 32) u60 60) u96 96) u124 124)
  have u69 := (R (R (R (R Z4464 u32 32) u60 60) u96 96) u124 124)
  have u53 := (R (R (R (R (R Z5648 u32 32) u60 60) u96 96) u117 117) u124 124)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s33684 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),(R (R Z5860 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1602 u96 96),Z7622,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4837 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z971,Z6831,Z971,Z971⟩,Z1899,(R u53 Z2839 53)⟩,⟨⟨Z489,(R (R Z5163 u60 60) u124 124),Z489,Z489⟩,⟨(R u7 Z1139 7),(R Z6980 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2078 u100 100),(R u121 Z3059 121)⟩,⟨⟨(R Z649 u69 69),Z5545,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1347 28),Z7265,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2313,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z866,Z6597,Z866,Z866⟩,⟨(R u36 Z1723 36),Z7707,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z344 7),(R (R Z4908 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z988 28),Z6864,(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z1950 u46 46) u54 54),(R Z2877 u117 117)⟩,⟨⟨Z529,(R (R Z5275 u60 60) u124 124),Z529,Z529⟩,⟨(R u71 Z1175 71),(R Z7036 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2123 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5615 u32 32) u60 60) u96 96) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1391 u92 92),(R Z7381 u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2406,Z3570⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z903,Z6741,Z903,Z903⟩,⟨(R Z1764 u100 100),Z7788,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2655⟩,⟨⟨(R u65 Z418 65),(R (R Z5010 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u53 Z1032 53),Z6892,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u7 Z1992 7),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z557,(R (R Z5371 u60 60) u124 124),Z557,Z557⟩,⟨(R Z1229 u96 96),Z7073,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2189,Z3375⟩,⟨⟨(R u71 Z742 71),(R (R Z5723 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7481 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2433,Z3644⟩⟩,⟨⟨⟨Z288,(R (R Z4749 u60 60) u124 124),Z288,Z288⟩,⟨(R Z942 u3 3),Z6794,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u36 Z1819 36),Z7822,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u36 Z2676 36)⟩,⟨⟨Z462,(R (R Z5071 u60 60) u124 124),Z462,Z462⟩,⟨(R (R Z1100 u30 30) u54 54),Z6919,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u36 Z2035 36),(R u121 Z2963 121)⟩,⟨⟨Z605,(R (R Z5462 u60 60) u124 124),Z605,Z605⟩,⟨(R u121 Z1277 121),(R Z7200 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2230,Z3447⟩,⟨⟨(R Z781 u32 32),(R (R Z5800 u60 60) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1553,Z7549,Z1553,Z1553⟩,Z2453,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5872 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z7641 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z331 71),Z4862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z975 28),Z6838,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z1920 u69 69) u117 117),Z2856⟩,⟨⟨Z493,(R (R Z5181 u60 60) u124 124),Z493,Z493⟩,⟨(R u7 Z1146 7),Z7001,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3211⟩,⟨⟨Z653,(R (R Z5570 u60 60) u124 124),Z653,Z653⟩,⟨Z1358,Z7278,Z1358,Z1358⟩,(R (R Z2320 u46 46) u61 61),Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,Z6717,Z879,Z879⟩,⟨Z1743,Z7726,Z1743,Z1743⟩,Z2613⟩,⟨⟨(R u71 Z364 71),(R (R Z4939 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z999,(R Z6872 u116 116),Z999,Z999⟩,Z1963,Z2888⟩,⟨⟨(R Z540 u67 67),(R (R Z5301 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1195,Z7046,Z1195,Z1195⟩,Z2131,Z3319⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5630 u32 32) u60 60) u96 96) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1397 28),Z7439,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2414,Z3589⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,⟨Z908,Z6755,Z908,Z908⟩,⟨(R u36 Z1773 36),(R Z7796 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2659⟩,⟨⟨(R u65 Z427 65),(R (R Z5027 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1060,Z6896,Z1060,Z1060⟩,(R u7 Z1997 7),(R u57 Z2939 57)⟩,⟨⟨Z574,(R (R Z5395 u60 60) u124 124),Z574,Z574⟩,⟨(R Z1233 u96 96),Z7077,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2213 u44 44),Z3386⟩,⟨⟨(R u71 Z749 71),(R (R Z5745 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 Z1479 94),Z7492,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2438,Z3653⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4766 u60 60) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z947,Z6805,Z947,Z947⟩,⟨(R u36 Z1825 36),Z7831,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u36 Z2685 36)⟩,⟨⟨Z473,(R (R Z5102 u32 32) u96 96),Z473,Z473⟩,⟨(R u94 Z1104 94),Z6932,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2044,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z625 u5 5),(R (R Z5479 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1288,Z7206,Z1288,Z1288⟩,(R u108 Z2269 108),Z3458⟩,⟨⟨Z785,(R (R Z5816 u60 60) u124 124),Z785,Z785⟩,⟨(R Z1574 u32 32),(R Z7576 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z6093 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z7660,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2563⟩,⟨⟨(R u7 Z335 7),(R (R Z4881 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z979 28),Z6853,(R u28 Z979 28),(R u28 Z979 28)⟩,Z1924,Z2860⟩,⟨⟨(R Z517 u3 3),(R (R Z5206 u60 60) u124 124),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u71 Z1161 71),Z7009,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2093 57),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5586 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1381,Z7298,Z1381,Z1381⟩,(R (R Z2342 u110 110) u125 125),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z888,Z6724,Z888,Z888⟩,⟨Z1756,Z7771,Z1756,Z1756⟩,Z2632⟩,⟨⟨(R u71 Z368 71),(R (R Z4977 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z6883 u116 116),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z1975 u110 110) u118 118),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R Z545 u67 67),(R (R Z5314 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1208 u32 32),Z7055,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2159 u44 44) u46 46),Z3341⟩,⟨⟨(R u7 Z720 7),(R (R Z5637 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),Z7456,(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,Z2425,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3880,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z913,(R Z6762 u116 116),Z913,Z913⟩,⟨Z1803,(R Z7801 u116 116),Z1803,Z1803⟩,(R Z2663 u116 116)⟩,⟨⟨Z436,(R (R Z5040 u60 60) u124 124),Z436,Z436⟩,⟨(R (R Z1074 u69 69) u117 117),Z6903,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u71 Z2013 71),(R u57 Z2946 57)⟩,⟨⟨(R u108 Z581 108),(R (R Z5415 u60 60) u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1242 57),Z7140,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2219 108),Z3422⟩,⟨⟨Z762,(R (R Z5766 u60 60) u124 124),Z762,Z762⟩,⟨(R Z1499 u125 125),Z7504,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2443,Z3677⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4800 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z958,Z6811,Z958,Z958⟩,⟨(R u36 Z1834 36),(R Z7848 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R (R u53 Z2741 53) u54 54) u61 61)⟩,⟨⟨Z480,(R (R Z5119 u32 32) u96 96),Z480,Z480⟩,⟨Z1114,Z6939,Z1114,Z1114⟩,Z2058,(R u57 Z3031 57)⟩,⟨⟨Z632,(R (R Z5501 u60 60) u124 124),Z632,Z632⟩,⟨(R Z1313 u30 30),Z7227,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3472⟩,⟨⟨Z797,Z5831,Z797,Z797⟩,⟨Z1591,(R Z7603 u116 116),Z1591,Z1591⟩,Z2489,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3803,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z854 65),Z6489,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z7672,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2582 u54 54)⟩,⟨⟨(R u7 Z340 7),(R (R Z4901 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z984 28),Z6857,(R u28 Z984 28),(R u28 Z984 28)⟩,Z1937,(R Z2873 u117 117)⟩,⟨⟨Z522,(R (R Z5242 u32 32) u96 96),Z522,Z522⟩,⟨(R u71 Z1169 71),Z7016,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2115 121),Z3256⟩,⟨⟨(R u94 Z684 94),(R (R Z5607 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1387,Z7317,Z1387,Z1387⟩,(R Z2347 u125 125),Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z6732,Z894,Z894⟩,⟨(R Z1760 u100 100),Z7779,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2638⟩,⟨⟨Z387,(R (R Z4985 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1022 u92 92) u116 116),Z6887,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u7 Z1984 7),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u28 Z549 28),(R (R Z5345 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1220,Z7063,Z1220,Z1220⟩,(R u108 Z2166 108),Z3355⟩,⟨⟨(R u71 Z733 71),(R (R Z5646 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,(R Z7466 u116 116),Z1447,Z1447⟩,Z2429,Z3610⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3884,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z926,Z6786,Z926,Z926⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7815 u116 116),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u36 Z2669 36)⟩,⟨⟨Z453,(R (R Z5056 u60 60) u124 124),Z453,Z453⟩,⟨Z1079,Z6911,Z1079,Z1079⟩,(R u71 Z2021 71),(R u121 Z2956 121)⟩,⟨⟨(R u108 Z590 108),(R (R Z5434 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1270 121),(R Z7170 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 Z2223 108),Z3428⟩,⟨⟨Z773,(R (R Z5786 u60 60) u124 124),Z773,Z773⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7520 u116 116),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2449,Z3712⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4829 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z967 u67 67),Z6817,(R Z967 u67 67),(R Z967 u67 67)⟩,Z1871,(R u53 Z2826 53)⟩,⟨⟨Z485,(R (R Z5124 u32 32) u96 96),Z485,Z485⟩,⟨Z1129,(R Z6957 u116 116),Z1129,Z1129⟩,Z2071,(R u121 Z3055 121)⟩,⟨⟨Z641,(R (R Z5515 u32 32) u96 96),Z641,Z641⟩,⟨(R u94 Z1331 94),Z7258,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3498⟩,⟨⟨Z806,(R (R Z5845 u60 60) u124 124),Z806,Z806⟩,⟨Z1597,Z7612,Z1597,Z1597⟩,(R u57 Z2509 57),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5862 u60 60) u124 124),Z811,Z811⟩,⟨(R Z1603 u96 96),(R Z7630 u116 116),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z321 71),Z4852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z972 28),Z6832,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1902,Z2842⟩,⟨⟨Z490,Z5167,Z490,Z490⟩,⟨(R u7 Z1141 7),Z6985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2079 u100 100),(R u121 Z3060 121)⟩,⟨⟨(R Z650 u69 69),(R (R Z5549 u60 60) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1349 28),Z7266,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2316 u46 46) u61 61),Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z869,Z6713,Z869,Z869⟩,⟨(R u36 Z1724 36),(R Z7710 u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R Z4919 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z989,Z6866,Z989,Z989⟩,Z1951,Z2878⟩,⟨⟨Z531,(R (R Z5283 u60 60) u124 124),Z531,Z531⟩,⟨Z1177,Z7038,Z1177,Z1177⟩,(R u121 Z2125 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z705,(R (R Z5616 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1392 u92 92),(R Z7421 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2407,Z3583⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3873,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z904,Z6743,Z904,Z904⟩,⟨Z1765,(R Z7789 u116 116),Z1765,Z1765⟩,Z2656⟩,⟨⟨(R u65 Z421 65),Z5014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1044 u5 5),Z6893,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1993 7),(R u57 Z2933 57)⟩,⟨⟨(R u28 Z558 28),Z5376,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1230 u96 96),Z7074,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2207,Z3382⟩,⟨⟨(R u71 Z745 71),(R (R Z5730 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1475 94),(R Z7486 u116 116),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2434,Z3645⟩⟩,⟨⟨⟨Z289,Z4751,Z289,Z289⟩,⟨(R Z943 u3 3),Z6795,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u36 Z1821 36),Z7824,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u36 Z2678 36)⟩,⟨⟨Z467,(R (R Z5086 u60 60) u124 124),Z467,Z467⟩,⟨(R (R Z1101 u30 30) u54 54),Z6923,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u36 Z2036 36),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z609,Z5464,Z609,Z609⟩,⟨(R u121 Z1279 121),Z7202,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2232,Z3451⟩,⟨⟨(R Z782 u32 32),(R (R Z5805 u60 60) u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1564,Z7558,Z1564,Z1564⟩,Z2454,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3783,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z840 65),Z6029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z7652,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4866 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z976,Z6848,Z976,Z976⟩,(R (R Z1921 u69 69) u117 117),Z2857⟩,⟨⟨Z503,(R (R Z5185 u60 60) u124 124),Z503,Z503⟩,⟨(R u7 Z1148 7),Z7004,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3231⟩,⟨⟨Z654,(R (R Z5575 u60 60) u124 124),Z654,Z654⟩,⟨Z1359,(R Z7285 u116 116),Z1359,Z1359⟩,Z2332,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,Z6719,Z881,Z881⟩,⟨Z1744,(R Z7732 u116 116),Z1744,Z1744⟩,Z2619⟩,⟨⟨(R u71 Z365 71),(R (R Z4950 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1002,Z6875,Z1002,Z1002⟩,(R (R Z1971 u110 110) u118 118),Z2897⟩,⟨⟨(R Z541 u67 67),(R (R Z5305 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1203 u32 32),Z7048,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2136,Z3322⟩,⟨⟨(R u7 Z714 7),(R (R Z5631 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1402 28),(R Z7442 u116 116),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2420,Z3591⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3877,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z909,Z6756,Z909,Z909⟩,⟨Z1779,Z7797,Z1779,Z1779⟩,(R Z2660 u116 116)⟩,⟨⟨(R u65 Z428 65),Z5031,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1070 u69 69),Z6898,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2007 71),(R u57 Z2940 57)⟩,⟨⟨(R u108 Z576 108),(R (R Z5401 u60 60) u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1234 u96 96),(R Z7080 u116 116),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2214 u44 44),Z3388⟩,⟨⟨(R u71 Z751 71),(R (R Z5750 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1481 94),Z7494,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2439,Z3656⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4782 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z948,Z6806,Z948,Z948⟩,⟨(R u36 Z1828 36),(R Z7832 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u53 Z2731 53)⟩,⟨⟨Z476,(R (R Z5113 u60 60) u124 124),Z476,Z476⟩,⟨Z1105,Z6933,Z1105,Z1105⟩,(R u36 Z2047 36),Z3018⟩,⟨⟨Z626,(R (R Z5486 u60 60) u124 124),Z626,Z626⟩,⟨(R u28 Z1290 28),Z7212,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u108 Z2272 108),Z3469⟩,⟨⟨Z788,(R (R Z5821 u60 60) u124 124),Z788,Z788⟩,⟨(R Z1578 u32 32),(R Z7586 u116 116),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z6313,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z7665 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2570⟩,⟨⟨(R u7 Z336 7),Z4886,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z980,(R Z6854 u116 116),Z980,Z980⟩,Z1925,Z2868⟩,⟨⟨(R Z518 u3 3),(R (R Z5209 u32 32) u96 96),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u71 Z1163 71),Z7010,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2095 57),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5602 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1384,Z7299,Z1384,Z1384⟩,(R (R Z2344 u110 110) u125 125),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z890,Z6725,Z890,Z890⟩,⟨Z1757,(R Z7774 u116 116),Z1757,Z1757⟩,Z2634⟩,⟨⟨(R u71 Z369 71),(R (R Z4980 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1019 u116 116),Z6884,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R (R Z1976 u110 110) u118 118),(R Z2903 u64 64)⟩,⟨⟨Z546,(R (R Z5325 u60 60) u124 124),Z546,Z546⟩,⟨Z1209,Z7059,Z1209,Z1209⟩,(R Z2161 u46 46),Z3351⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5641 u32 32) u60 60) u96 96) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u28 Z1418 28) u60 60),Z7458,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2426,Z3596⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3881,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z914,Z6764,Z914,Z914⟩,⟨Z1805,(R Z7806 u116 116),Z1805,Z1805⟩,(R Z2664 u116 116)⟩,⟨⟨Z440,(R (R Z5045 u60 60) u124 124),Z440,Z440⟩,⟨(R (R Z1075 u69 69) u117 117),Z6905,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u71 Z2016 71),(R u57 Z2947 57)⟩,⟨⟨Z583,(R (R Z5417 u60 60) u124 124),Z583,Z583⟩,⟨(R u57 Z1248 57),Z7142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2220 108),Z3424⟩,⟨⟨Z765,(R (R Z5772 u60 60) u124 124),Z765,Z765⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7505,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2444,Z3707⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4811 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z961,Z6812,Z961,Z961⟩,⟨(R u36 Z1837 36),(R Z7852 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R (R u53 Z2743 53) u54 54) u61 61)⟩,⟨⟨Z481,(R (R Z5120 u32 32) u96 96),Z481,Z481⟩,⟨(R u94 Z1116 94),Z6940,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2059,(R u57 Z3032 57)⟩,⟨⟨Z635,(R (R Z5506 u60 60) u124 124),Z635,Z635⟩,⟨(R u94 Z1319 94),Z7241,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u108 (R Z2290 u100 100) 108),Z3473⟩,⟨⟨Z799,(R (R Z5835 u60 60) u124 124),Z799,Z799⟩,⟨Z1592,Z7605,Z1592,Z1592⟩,(R u108 Z2498 108),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3805,Z35,Z35⟩,⟨(R u65 Z856 65),Z6513,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z7673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u7 Z341 7),(R (R Z4903 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z985 28),Z6858,(R u28 Z985 28),(R u28 Z985 28)⟩,(R (R Z1945 u46 46) u54 54),(R Z2874 u117 117)⟩,⟨⟨Z523,(R (R (R (R Z5245 u32 32) u60 60) u96 96) u124 124),Z523,Z523⟩,⟨(R u71 Z1171 71),(R Z7020 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2117 121),Z3257⟩,⟨⟨(R u94 Z686 94),(R (R Z5608 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1388 u92 92),Z7332,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2401,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z6733,Z897,Z897⟩,⟨(R Z1761 u100 100),(R Z7780 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2639⟩,⟨⟨(R u1 Z389 1),(R (R Z4986 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1023,Z6888,Z1023,Z1023⟩,(R u7 Z1986 7),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z551,(R (R Z5346 u32 32) u96 96),Z551,Z551⟩,⟨Z1221,(R Z7066 u116 116),Z1221,Z1221⟩,Z2171,Z3357⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5650 u32 32) u60 60) u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1461,(R Z7472 u116 116),Z1461,Z1461⟩,Z2430,Z3611⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3885,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z938 u3 3),Z6788,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7816,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2670⟩,⟨⟨Z456,(R (R Z5060 u32 32) u96 96),Z456,Z456⟩,⟨Z1082,Z6912,Z1082,Z1082⟩,(R u71 Z2022 71),(R u121 Z2957 121)⟩,⟨⟨(R Z593 u92 92),(R (R Z5437 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1271 121),(R Z7172 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2224 108),Z3430⟩,⟨⟨Z776,(R (R Z5788 u60 60) u124 124),Z776,Z776⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7521,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2450,Z3713⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4832 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z968 u67 67),Z6818,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u53 Z1874 53),(R u53 Z2827 53)⟩,⟨⟨Z486,(R (R (R (R Z5125 u32 32) u60 60) u96 96) u124 124),Z486,Z486⟩,⟨(R u7 Z1132 7),Z6963,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2072,(R u121 Z3056 121)⟩,⟨⟨Z644,(R (R Z5516 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1338 u92 92) u122 122),Z7259,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3500⟩,⟨⟨(R Z807 u96 96),(R (R Z5850 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1598,Z7613,Z1598,Z1598⟩,(R u57 (R u53 Z2512 53) 57),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z5866 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u96 96),Z7631,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z322 71),Z4856,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z973,Z6834,Z973,Z973⟩,Z1908,Z2843⟩,⟨⟨Z491,(R (R Z5170 u60 60) u124 124),Z491,Z491⟩,⟨(R u7 Z1143 7),Z6987,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2081 u100 100),(R Z3069 u124 124)⟩,⟨⟨(R Z651 u69 69),(R (R Z5557 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1352,Z7267,Z1352,Z1352⟩,(R (R Z2318 u46 46) u61 61),Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z875,Z6715,Z875,Z875⟩,⟨(R u36 Z1726 36),Z7713,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u71 Z362 71),(R (R Z4924 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z990 28),(R Z6867 u116 116),(R u28 Z990 28),(R u28 Z990 28)⟩,Z1954,Z2884⟩,⟨⟨Z535,(R (R Z5290 u60 60) u124 124),Z535,Z535⟩,⟨Z1182,Z7044,Z1182,Z1182⟩,(R u121 Z2126 121),(R Z3263 u125 125)⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5623 u32 32) u60 60) u96 96) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1393,Z7436,Z1393,Z1393⟩,Z2408,Z3585⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,⟨Z905,(R Z6746 u116 116),Z905,Z905⟩,⟨(R u36 Z1770 36),Z7790,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2657⟩,⟨⟨(R u65 Z422 65),(R (R Z5019 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1050,Z6894,Z1050,Z1050⟩,(R u7 Z1995 7),(R u57 Z2935 57)⟩,⟨⟨(R u28 Z560 28),(R (R Z5380 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1231,Z7075,Z1231,Z1231⟩,(R Z2210 u44 44),Z3384⟩,⟨⟨(R u71 Z746 71),(R (R Z5736 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1476 94),(R Z7488 u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2435,Z3647⟩⟩,⟨⟨⟨Z291,Z4754,Z291,Z291⟩,⟨Z944,Z6799,Z944,Z944⟩,⟨(R u36 Z1822 36),(R Z7825 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2679⟩,⟨⟨Z469,Z5092,Z469,Z469⟩,⟨(R (R Z1102 u30 30) u54 54),Z6924,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u36 Z2041 36),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z615,Z5468,Z615,Z615⟩,⟨(R u121 Z1280 121),Z7203,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2233,Z3454⟩,⟨⟨(R Z783 u32 32),(R (R Z5809 u60 60) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1566,(R Z7564 u116 116),Z1566,Z1566⟩,Z2463,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z6041,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z7655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2556 u117 117)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4874 u60 60) u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z977,Z6849,Z977,Z977⟩,(R (R Z1922 u69 69) u117 117),Z2858⟩,⟨⟨(R Z514 u3 3),(R (R Z5190 u60 60) u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u7 Z1149 7),Z7006,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z657,(R (R Z5579 u60 60) u124 124),Z657,Z657⟩,⟨Z1378,Z7293,Z1378,Z1378⟩,Z2334,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z6720,Z882,Z882⟩,⟨Z1746,Z7769,Z1746,Z1746⟩,Z2620⟩,⟨⟨(R u71 Z366 71),(R (R Z4953 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1008,(R Z6876 u116 116),Z1008,Z1008⟩,(R Z1973 u118 118),(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z543 u67 67),(R (R Z5310 u60 60) u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1205,(R Z7051 u116 116),Z1205,Z1205⟩,Z2145,Z3326⟩,⟨⟨(R u7 Z716 7),(R (R Z5632 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1408 28),Z7453,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2423,Z3593⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3878,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z910,Z6757,Z910,Z910⟩,⟨Z1782,Z7798,Z1782,Z1782⟩,(R Z2661 u116 116)⟩,⟨⟨(R u65 Z430 65),(R (R Z5034 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6899 u116 116),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u71 Z2010 71),(R u57 Z2941 57)⟩,⟨⟨Z577,(R (R Z5406 u60 60) u124 124),Z577,Z577⟩,⟨Z1235,Z7121,Z1235,Z1235⟩,(R u108 Z2216 108),Z3390⟩,⟨⟨Z754,(R (R Z5752 u60 60) u124 124),Z754,Z754⟩,⟨Z1485,Z7498,Z1485,Z1485⟩,Z2440,Z3658⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4786 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z950,Z6807,Z950,Z950⟩,⟨(R u36 Z1830 36),(R Z7842 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u53 Z2735 53)⟩,⟨⟨Z478,(R (R Z5116 u32 32) u96 96),Z478,Z478⟩,⟨(R u94 Z1107 94),Z6937,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u36 Z2048 36),(R u57 Z3029 57)⟩,⟨⟨Z629,(R (R Z5492 u60 60) u124 124),Z629,Z629⟩,⟨(R u28 Z1291 28),Z7221,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u108 Z2275 108),Z3470⟩,⟨⟨Z791,(R (R Z5826 u60 60) u124 124),Z791,Z791⟩,⟨Z1579,Z7597,Z1579,Z1579⟩,(R u108 Z2485 108),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z6341 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z7667,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2576⟩,⟨⟨(R u7 Z337 7),(R (R Z4892 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z982,Z6855,Z982,Z982⟩,Z1928,Z2869⟩,⟨⟨(R Z519 u3 3),(R (R Z5233 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u71 Z1165 71),(R Z7014 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2099 57),Z3254⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5605 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1385,Z7300,Z1385,Z1385⟩,(R (R Z2345 u110 110) u125 125),Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z891,Z6726,Z891,Z891⟩,⟨Z1758,Z7775,Z1758,Z1758⟩,Z2635⟩,⟨⟨(R u71 Z370 71),(R (R Z4982 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6885,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z1977,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z547,(R (R Z5338 u60 60) u124 124),Z547,Z547⟩,⟨Z1212,Z7060,Z1212,Z1212⟩,(R (R Z2162 u44 44) u46 46),Z3352⟩,⟨⟨(R u7 Z723 7),(R (R Z5642 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z7459 u116 116),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,Z2427,Z3606⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z915,Z6784,Z915,Z915⟩,⟨Z1808,Z7809,Z1808,Z1808⟩,Z2665⟩,⟨⟨Z450,(R (R Z5049 u60 60) u124 124),Z450,Z450⟩,⟨Z1076,Z6906,Z1076,Z1076⟩,(R u71 Z2018 71),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u108 Z585 108),(R (R Z5429 u60 60) u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u121 Z1265 121),(R Z7150 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 Z2221 108),Z3425⟩,⟨⟨Z769,(R (R Z5777 u60 60) u124 124),Z769,Z769⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7510 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2446,Z3708⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4813 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z964 u67 67),Z6813,(R Z964 u67 67),(R Z964 u67 67)⟩,(R (R u36 Z1839 36) u44 44),(R (R (R u53 Z2744 53) u54 54) u61 61)⟩,⟨⟨Z482,(R (R Z5121 u32 32) u96 96),Z482,Z482⟩,⟨(R u94 Z1119 94),(R Z6944 u116 116),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2064,(R u57 Z3033 57)⟩,⟨⟨Z637,(R (R Z5508 u60 60) u124 124),Z637,Z637⟩,⟨(R u94 Z1320 94),Z7243,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R u108 Z2291 108) u124 124),Z3475⟩,⟨⟨Z802,(R (R Z5837 u60 60) u124 124),Z802,Z802⟩,⟨Z1594,Z7607,Z1594,Z1594⟩,(R (R Z2504 u110 110) u128 128),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z6525 u116 116),Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z7687 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u7 Z342 7),Z4904,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z986,(R Z6861 u116 116),Z986,Z986⟩,(R (R Z1948 u46 46) u54 54),(R Z2875 u117 117)⟩,⟨⟨Z525,(R (R Z5266 u60 60) u124 124),Z525,Z525⟩,⟨(R u71 Z1172 71),Z7026,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2119 121),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),(R (R Z5610 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1389 u92 92),Z7362,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2402,Z3566⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z899,Z6739,Z899,Z899⟩,⟨(R Z1762 u100 100),Z7781,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2651⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4989 u32 32) u60 60) u96 96) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u53 Z1027 53),Z6889,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u7 Z1987 7),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u28 Z552 28),(R (R Z5347 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1224,Z7068,Z1224,Z1224⟩,(R u108 Z2177 108),Z3372⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5652 u32 32) u60 60) u96 96) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7473,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2431,Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z940 u3 3),(R Z6791 u116 116),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z7817 u116 116),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u36 Z2672 36)⟩,⟨⟨Z459,Z5063,Z459,Z459⟩,⟨Z1088,(R Z6915 u116 116),Z1088,Z1088⟩,(R u71 Z2023 71),(R u121 Z2961 121)⟩,⟨⟨Z599,(R (R Z5438 u32 32) u96 96),Z599,Z599⟩,⟨(R u121 Z1274 121),Z7176,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2225 108),Z3443⟩,⟨⟨(R Z779 u32 32),(R (R Z5794 u60 60) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7531,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2451,Z3715⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4833 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z969 u67 67),Z6821,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u53 Z1879 53),Z2830⟩,⟨⟨Z487,(R (R Z5146 u60 60) u124 124),Z487,Z487⟩,⟨(R u7 Z1135 7),(R Z6969 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2076,(R u121 Z3057 121)⟩,⟨⟨(R Z646 u69 69),(R (R (R (R Z5519 u32 32) u60 60) u96 96) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1341,Z7260,Z1341,Z1341⟩,Z2295,Z3501⟩,⟨⟨(R Z808 u96 96),(R (R Z5852 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1600 u96 96),Z7615,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5868 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1605,(R Z7632 u116 116),Z1605,Z1605⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4857 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z974,(R Z6837 u116 116),Z974,Z974⟩,(R Z1919 u69 69),Z2850⟩,⟨⟨Z492,(R (R Z5176 u60 60) u124 124),Z492,Z492⟩,⟨(R u7 Z1145 7),(R Z6990 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2082 u100 100),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z652,(R (R Z5564 u60 60) u124 124),Z652,Z652⟩,⟨Z1355,Z7273,Z1355,Z1355⟩,(R (R Z2319 u46 46) u61 61),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,Z6716,Z877,Z877⟩,⟨Z1729,Z7717,Z1729,Z1729⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z363 71),(R (R Z4935 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z997,Z6869,Z997,Z997⟩,Z1957,Z2885⟩,⟨⟨Z538,(R (R Z5296 u60 60) u124 124),Z538,Z538⟩,⟨Z1186,Z7045,Z1186,Z1186⟩,(R u121 Z2128 121),Z3318⟩,⟨⟨(R u7 Z710 7),(R (R Z5624 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1396 28),Z7437,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2413,Z3586⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z906,Z6749,Z906,Z906⟩,⟨(R u36 Z1771 36),Z7795,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2658⟩,⟨⟨(R u65 Z424 65),Z5022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1054,Z6895,Z1054,Z1054⟩,(R u7 Z1996 7),(R u57 Z2936 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z5388 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1232 u96 96),Z7076,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2212 u44 44),Z3385⟩,⟨⟨(R u71 Z748 71),(R (R Z5741 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1478 94),Z7490,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2437,Z3651⟩⟩,⟨⟨⟨Z292,(R (R Z4755 u32 32) u96 96),Z292,Z292⟩,⟨Z945,(R Z6804 u116 116),Z945,Z945⟩,⟨(R u36 Z1824 36),(R Z7830 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u36 Z2682 36)⟩,⟨⟨Z470,(R (R Z5100 u60 60) u124 124),Z470,Z470⟩,⟨Z1103,Z6925,Z1103,Z1103⟩,(R u36 Z2042 36),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z620 u5 5),(R (R Z5471 u60 60) u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1282,Z7204,Z1282,Z1282⟩,Z2241,Z3456⟩,⟨⟨(R Z784 u32 32),(R (R Z5814 u60 60) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1568,(R Z7566 u116 116),Z1568,Z1568⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z6073,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z7659,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560⟩,⟨⟨Z334,Z4878,Z334,Z334⟩,⟨(R u28 Z978 28),Z6851,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z1923 u69 69) u117 117),Z2859⟩,⟨⟨(R Z515 u3 3),(R (R Z5192 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u71 Z1158 71),Z7008,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2091 57),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z663,(R (R Z5584 u60 60) u124 124),Z663,Z663⟩,⟨Z1379,Z7294,Z1379,Z1379⟩,Z2336,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z887,Z6723,Z887,Z887⟩,⟨Z1755,Z7770,Z1755,Z1755⟩,Z2623⟩,⟨⟨(R u71 Z367 71),(R (R Z4964 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1017 u92 92),(R Z6881 u116 116),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z1974 u110 110) u118 118),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z544 u67 67),(R (R Z5312 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1207 u32 32),Z7054,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2157 u44 44) u46 46),Z3335⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5636 u32 32) u60 60) u96 96) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u28 Z1415 28) u32 32),Z7454,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2424,Z3594⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3879,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z911,Z6759,Z911,Z911⟩,⟨(R Z1791 u3 3),Z7800,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u65 Z431 65),Z5037,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6900,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u71 Z2012 71),(R u57 Z2945 57)⟩,⟨⟨(R u108 Z579 108),(R (R Z5410 u60 60) u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u57 Z1239 57),Z7137,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2217 108),Z3415⟩,⟨⟨Z758,(R (R Z5759 u60 60) u124 124),Z758,Z758⟩,⟨Z1487,(R Z7499 u116 116),Z1487,Z1487⟩,Z2441,Z3675⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4797 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z952,Z6810,Z952,Z952⟩,⟨(R u36 Z1831 36),(R Z7846 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R (R u53 Z2740 53) u54 54) u61 61)⟩,⟨⟨Z479,(R (R Z5117 u32 32) u96 96),Z479,Z479⟩,⟨(R u94 Z1113 94),Z6938,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R u36 Z2049 36),(R u57 Z3030 57)⟩,⟨⟨Z631,(R (R Z5497 u60 60) u124 124),Z631,Z631⟩,⟨(R u28 Z1302 28),(R Z7225 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u108 Z2281 108),Z3471⟩,⟨⟨Z795,(R (R Z5830 u60 60) u124 124),Z795,Z795⟩,⟨Z1590,Z7599,Z1590,Z1590⟩,(R u108 Z2487 108),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z6457,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z7671 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2581 u54 54)⟩,⟨⟨(R u7 Z339 7),(R (R Z4896 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z983,Z6856,Z983,Z983⟩,Z1931,(R Z2872 u117 117)⟩,⟨⟨Z520,(R (R Z5241 u32 32) u96 96),Z520,Z520⟩,⟨(R u71 Z1167 71),Z7015,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2112 121),Z3255⟩,⟨⟨(R u94 Z681 94),(R (R (R (R Z5606 u32 32) u60 60) u96 96) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1386,(R Z7305 u116 116),Z1386,Z1386⟩,(R (R Z2346 u110 110) u125 125),Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z892,Z6731,Z892,Z892⟩,⟨(R Z1759 u100 100),Z7777,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2637⟩,⟨⟨Z386,(R (R Z4984 u32 32) u96 96),Z386,Z386⟩,⟨(R (R Z1021 u92 92) u116 116),Z6886,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u7 Z1981 7),Z2914⟩,⟨⟨Z548,(R (R Z5343 u32 32) u96 96),Z548,Z548⟩,⟨Z1215,Z7061,Z1215,Z1215⟩,(R u108 Z2164 108),Z3353⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5645 u32 32) u60 60) u96 96) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),Z7460,(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,Z2428,Z3609⟩⟩,⟨⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z917,Z6785,Z917,Z917⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z7810 u116 116),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2667⟩,⟨⟨Z452,(R (R Z5054 u60 60) u124 124),Z452,Z452⟩,⟨Z1077,Z6909,Z1077,Z1077⟩,(R u71 Z2019 71),(R u121 Z2955 121)⟩,⟨⟨(R u108 Z587 108),(R (R Z5433 u32 32) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u121 Z1268 121),Z7164,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 Z2222 108),Z3427⟩,⟨⟨Z771,(R (R Z5781 u60 60) u124 124),Z771,Z771⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7515,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2448,Z3710⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4824 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z966 u67 67),(R Z6816 u116 116),(R Z966 u67 67),(R Z966 u67 67)⟩,(R (R u36 Z1842 36) u44 44),Z2825⟩,⟨⟨Z484,(R (R Z5122 u32 32) u96 96),Z484,Z484⟩,⟨(R Z1125 u118 118),Z6952,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2070,(R u57 Z3034 57)⟩,⟨⟨Z638,(R (R Z5511 u32 32) u96 96),Z638,Z638⟩,⟨Z1322,Z7257,Z1322,Z1322⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3489⟩,⟨⟨(R Z805 u96 96),(R (R Z5841 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1595,Z7609,Z1595,Z1595⟩,Z2507,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z6589,Z864,Z864⟩,⟨Z1712,Z7705,Z1712,Z1712⟩,Z2596⟩,⟨⟨(R u7 Z343 7),Z4907,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z987 28),Z6862,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z1949 u46 46) u54 54),Z2876⟩,⟨⟨Z526,Z5271,Z526,Z526⟩,⟨(R u71 Z1174 71),(R Z7029 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2121 121),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u94 Z695 94),(R (R Z5612 u32 32) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1390 u92 92),Z7367,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2404,Z3568⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z902,Z6740,Z902,Z902⟩,⟨Z1763,Z7786,Z1763,Z1763⟩,Z2652⟩,⟨⟨(R u65 Z415 65),(R (R Z4990 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u53 Z1030 53),Z6890,(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u7 Z1990 7),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u28 Z554 28),(R (R (R (R Z5350 u32 32) u60 60) u96 96) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1227,Z7069,Z1227,Z1227⟩,(R (R Z2187 u110 110) u122 122),Z3373⟩,⟨⟨(R u71 Z740 71),(R (R Z5715 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7477 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2432,Z3620⟩⟩,⟨⟨⟨Z286,(R (R Z4738 u32 32) u96 96),Z286,Z286⟩,⟨(R Z941 u3 3),Z6793,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1817 u67 67),(R Z7821 u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2673⟩,⟨⟨Z460,Z5067,Z460,Z460⟩,⟨(R (R Z1098 u30 30) u54 54),Z6918,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2030,(R u121 Z2962 121)⟩,⟨⟨Z602,(R (R (R (R Z5441 u32 32) u60 60) u96 96) u124 124),Z602,Z602⟩,⟨(R u121 Z1276 121),Z7193,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2226,Z3446⟩,⟨⟨Z780,Z5795,Z780,Z780⟩,⟨(R (R u94 Z1547 94) u96 96),Z7538,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2452,Z3716⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z4836 u32 32) u60 60) u96 96) u124 124),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z970,(R Z6827 u116 116),Z970,Z970⟩,Z1898,(R u53 Z2836 53)⟩,⟨⟨Z488,(R (R Z5155 u60 60) u124 124),Z488,Z488⟩,⟨(R u7 Z1137 7),Z6975,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2077 u100 100),(R u121 Z3058 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z5540 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1346 28),(R Z7263 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2310,Z3503⟩,⟨⟨(R Z809 u96 96),(R (R Z5855 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1601 u96 96),(R Z7621 u116 116),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u57 Z2521 57),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33684 ok33684)
