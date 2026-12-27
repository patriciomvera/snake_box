import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119855827861568) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1008908577555349562) (lf 15503515811) (lf 15503515811)) (lf 113813212455107) (lf 1666396739890462770)) (node (node (lf 81000834017446539126980612) (lf 1116991673835913268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1053954476413370444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134419) (lf 3547567)) (node (node (lf 12147957893) (lf 1117002669220626460) (lf 12147957893) (lf 12147957893)) (node (lf 9076626847213796245654) (lf 6789149491433807593480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3506491)) (node (node (lf 103914654638221) (lf 1008905279020466228) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 6789149506826970382372) (lf 14161584323) (lf 14161584323)) (lf 135805324288199) (lf 3359091))) (node (node (node (lf 1335443) (lf 1026932871938015243) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 9150620990736868098106) (lf 12416491657) (lf 12416491657)) (lf 42336231399437) (lf 2023543)) (node (node (lf 647179) (lf 128653061865536) (lf 647179) (lf 647179)) (node (lf 855780697969082534) (lf 7896161338824648720460) (lf 855780697969082534) (lf 855780697969082534)) (lf 52232775720983) (lf 3260687)) (node (node (lf 10256777044239291965446) (lf 8633886968994110799916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1116994424628740248) (lf 7453232280287582666764) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 53332690018385) (lf 3457357)) (node (node (lf 53330676293661) (lf 9150539922645040398388) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 828753596270444582) (lf 125907840311491) (lf 125907840311491)) (lf 1908967) (lf 126452897726475))) (node (node (node (lf 13221601413) (lf 1053962168632688730) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1035940071326974016) (lf 58827831894059) (lf 58827831894059)) (lf 1695823) (lf 16577650871)) (node (node (lf 5435957257) (lf 1008923974476496982) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 9150566961834990714964) (lf 12148170915) (lf 12148170915)) (lf 66526963769429) (lf 3522845)) (node (node (lf 828750302635278472) (lf 918844286689706028) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846779546229620890) (lf 8560199054298754662412) (lf 846779546229620890) (lf 846779546229620890)) (lf 7181492323) (lf 3227993)) (node (node (lf 2885984291) (lf 918834384642506806) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 909820589123387434) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098538) (lf 109962705862667))) (node (node (node (lf 13490004101) (lf 85772108038172) (lf 13490004101) (lf 13490004101)) (node (lf 1053944579064422562) (lf 1008926169741606976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1513254010252525584) (lf 1941693)) (node (node (lf 1466515) (lf 9150359765465805717532) (lf 1466515) (lf 1466515)) (node (lf 12685090997) (lf 9150612001129799385178) (lf 12685090997) (lf 12685090997)) (lf 120410684874907) (lf 3506477)) (node (node (lf 18143888236557) (lf 900819993112264756) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192430) (lf 6789167515727921758234) (lf 105015844192430) (lf 105015844192430)) (lf 1603336999258325028) (lf 3391845)) (node (node (lf 11611185315) (lf 9150539923744552026166) (lf 11611185315) (lf 11611185315)) (node (lf 128106595147973) (lf 1044942873072304196) (lf 128106595147973) (lf 128106595147973)) (lf 15906676909) (lf 1053941275965161483)))) (node (node (node (node (lf 548869) (lf 123151745286155) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 963880283903017018) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 129207314784459) (lf 2007219)) (node (node (lf 112710479126669) (lf 102264782454842) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 1008922878186094676) (lf 3288719403) (lf 3288719403)) (lf 1744981) (lf 3227913)) (node (node (lf 14295474309) (lf 8486457122796149047324) (lf 14295474309) (lf 14295474309)) (node (lf 35737953558581) (lf 6272586616372495335436) (lf 35737953558581) (lf 35737953558581)) (lf 12913153249393488019486) (lf 3178821)) (node (node (lf 2214846491) (lf 1116991671687970868) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 7010591500505180471332) (lf 15235342531) (lf 15235342531)) (lf 1108013067185963206) (lf 3506547))) (node (node (node (lf 872488965) (lf 1117004865827602443) (lf 872488965) (lf 872488965)) (node (lf 15637881009) (lf 117661166649408) (lf 15637881009) (lf 15637881009)) (lf 1495237412451287052) (lf 7986798679)) (node (node (lf 1433745) (lf 123158725328992) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 8265105227498765598796) (lf 11879702701) (lf 11879702701)) (lf 122609976631447) (lf 3211543)) (node (node (lf 118209782145171) (lf 9150404810258172526636) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 765688908372852748) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332689952801) (lf 3211601)) (node (node (lf 10625756967207516225552) (lf 8634058110177997701172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342661) (lf 828753598283710502) (lf 112713432342661) (lf 112713432342661)) (lf 16712016101) (lf 102264782405643))) (node (node (node (lf 73735) (lf 1026943867054456843) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 981901273039798336) (lf 102816082665643) (lf 102816082665643)) (lf 7449747535) (lf 8121032761)) (node (node (lf 9731940489) (lf 1117010365533585494) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 7896161321232462676012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 6125057705276382412822) (lf 12685107357) (lf 12685107357)) (lf 15369789603) (lf 3391835)) (node (node (lf 12013838499) (lf 1008906378532094006) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1044931877553242160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129758144512170) (lf 1008900880973791243))) (node (node (node (lf 13490135177) (lf 963864888458526764) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 1117012562409111616) (lf 24741897609229) (lf 24741897609229)) (lf 1728595) (lf 2015454)) (node (node (lf 14161207443) (lf 819740898383806492) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 9150621011627589025888) (lf 34638441930791) (lf 34638441930791)) (lf 990912328639266970) (lf 3375413)) (node (node (lf 156132597514252) (lf 8043600170231632674868) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356162593) (lf 765696606430642202) (lf 35738356162593) (lf 35738356162593)) (lf 128108474179749) (lf 3539301)) (node (node (lf 125906229436579) (lf 9150548930943806783542) (lf 125906229436579) (lf 125906229436579)) (lf 127556839325892) (lf 15906709681) (lf 981884780365135883)))) (node (node (node (node (lf 548883) (lf 136347495432199) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 1035937877941076026) (lf 12416589991) (lf 12416589991)) (lf 981897982156300482) (lf 1859795)) (node (node (lf 774704907479523460) (lf 13423018048) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243495) (lf 1117010368754810966) (lf 4228243495) (lf 4228243495)) (lf 186922681647172) (lf 3178765)) (node (node (lf 954848893111255172) (lf 8412724189696705167388) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416639157) (lf 6272613637970259607564) (lf 12416639157) (lf 12416639157)) (lf 123710025162959) (lf 3211591)) (node (node (lf 2080595991) (lf 1026930678283665460) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 909817292064899108) (lf 1613893) (lf 1613893)) (lf 1108013067185733798) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1117009263874179083) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230564) (lf 126457259802688) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 130305886871693) (lf 16712130791)) (node (node (lf 113261375783046) (lf 1026932875427872844) (lf 113261375783046) (lf 113261375783046)) (node (lf 11879686289) (lf 8634085144969901506636) (lf 11879686289) (lf 11879686289)) (lf 1108007568553951430) (lf 3162395)) (node (node (lf 963870385950048390) (lf 954857684640202796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 7453277316283856453644) (lf 103916399583387) (lf 103916399583387)) (lf 15101313244) (lf 3342673)) (node (node (lf 123705863905425) (lf 9150611980239078457396) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377247941) (lf 909818391576526886) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481) (lf 125354526933003))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 1053958868151468096) (lf 129205167038635) (lf 129205167038635)) (lf 6375989319) (lf 1121531563521933496)) (node (node (lf 11879456905) (lf 1053965468308422752) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 9150566962934502342742) (lf 1482805) (lf 1482805)) (lf 1558297154224209946) (lf 3162407)) (node (node (lf 120409073885339) (lf 9150548925446248644652) (lf 120409073885339) (lf 120409073885339)) (node (lf 851282596235411612) (lf 828744800714293270) (lf 851282596235411612) (lf 851282596235411612)) (lf 15772442819) (lf 3539291)) (node (node (lf 15235080355) (lf 1116992771199598646) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 891813887195267128) (lf 127007486189767) (lf 127007486189767)) (lf 1941739) (lf 1116987273641295883))) (node (node (node (lf 352267) (lf 819754098428919860) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 1117015860944044096) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6107586627) (lf 16510599358)) (node (node (lf 12147957907) (lf 109961632284700) (lf 12147957907) (lf 12147957907)) (node (lf 93696104730989123407855654) (lf 9150639029324633423974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832853197) (lf 3506485)) (node (node (lf 121506840682651) (lf 9150404814656219037748) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362477601) (lf 909811794506760218) (lf 4362477601) (lf 4362477601)) (lf 9003074083391570215076) (lf 3457387)) (node (node (lf 12148056197) (lf 9150593966940080570422) (lf 12148056197) (lf 12148056197)) (lf 127556839325832) (lf 1900720) (lf 981886979388424203)))) (node (node (node (node (lf 1335429) (lf 123158724870155) (lf 1335429) (lf 1335429)) (node (lf 15637733513) (lf 9150539925943575281722) (lf 15637733513) (lf 15637733513)) (lf 1053962173398212802) (lf 2040053)) (node (node (lf 918828892453707908) (lf 119856968712256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819243183) (lf 1117015866312949856) (lf 12819243183) (lf 12819243183)) (lf 1098999269653364932) (lf 3326221)) (node (node (lf 954862087519273092) (lf 8634112140179386712092) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 136901614297241) (lf 7453223273088327909388) (lf 136901614297241) (lf 136901614297241)) (lf 14967070927) (lf 3162443)) (node (node (lf 6375596055) (lf 9150503893848021368884) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512599404548) (lf 7010591501604692099110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638257893) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1117010363385823243) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432214152) (lf 963882476215304256) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1062962225558880396) (lf 2023639)) (node (node (lf 3288473613) (lf 1008922874964869204) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150621000632472748108) (lf 3959857203) (lf 3959857203)) (lf 1108007568553853078) (lf 3326235)) (node (node (lf 101715631349911) (lf 1026915279751872556) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 828739303156154380) (lf 102816351084699) (lf 102816351084699)) (lf 15101296800) (lf 3473749)) (node (node (lf 123156108116112) (lf 7527109351664846848054) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172896167502018) (lf 7453367404769078444074) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712016073) (lf 810742494416699403))) (node (node (node (lf 1122313) (lf 1053968763756265483) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 1026938369496236096) (lf 837765199746654370) (lf 837765199746654370)) (lf 14966972619) (lf 2007277)) (node (node (lf 1812127763) (lf 1117021360649863274) (lf 1812127763) (lf 1812127763)) (node (lf 169328549208100) (lf 9150621006130030886998) (lf 169328549208100) (lf 169328549208100)) (lf 122610379350171) (lf 3309867)) (node (node (lf 119859250954395) (lf 9150611975841031946284) (lf 119859250954395) (lf 119859250954395)) (node (lf 34638576148527) (lf 6272640667264605274138) (lf 34638576148527) (lf 34638576148527)) (lf 57731139264581) (lf 3318163)) (node (node (lf 1351717) (lf 8633995060882726027318) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 101160975990840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941733) (lf 918833285130780683))) (node (node (node (lf 42333143932933) (lf 954862087250280500) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 1053968763756265536) (lf 130304007577771) (lf 130304007577771)) (lf 14295916739) (lf 3195139)) (node (node (lf 14295670931) (lf 1026906483658850332) (lf 14295670931) (lf 14295670931)) (node (lf 105015642841239) (lf 1103483074916057126) (lf 105015642841239) (lf 105015642841239)) (lf 15101304989) (lf 3359035)) (node (node (lf 103914386186381) (lf 918833285130879028) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570601027) (lf 7305739403486046912544) (lf 5570601027) (lf 5570601027)) (lf 61029942616103) (lf 3285391)) (node (node (lf 125906229436549) (lf 109963645550650) (lf 125906229436549) (lf 125906229436549)) (lf 58829979639883) (lf 974899) (lf 116557292929088))))) (node (node (node (node (node (lf 90117) (lf 119852807749643) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 1026922976333267002) (lf 12282355879) (lf 12282355879)) (lf 120410416455883) (lf 2023669)) (node (node (lf 81000834017453136398098442) (lf 100065759199286) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 1117004871196672076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698569923) (lf 3383707)) (node (node (lf 14295441541) (lf 8633995046589074866204) (lf 14295441541) (lf 14295441541)) (node (lf 9076653869361651826838) (lf 7453250292487068925960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690034775) (lf 3522875)) (node (node (lf 12684861581) (lf 1026919677798383668) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 7010510435711887654948) (lf 15235326147) (lf 15235326147)) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 1597587) (lf 1053954470104891403) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 9150639005135377612858) (lf 15637880997) (lf 15637880997)) (lf 44535388872717) (lf 8121147495)) (node (node (lf 385055) (lf 136349643374656) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 8265096220299510841420) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3293455)) (node (node (lf 100615582834835) (lf 9150395803058917769260) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 7305676342096147333132) (lf 1531963) (lf 1531963)) (lf 6510338137) (lf 3490125)) (node (node (lf 10625612834976808796176) (lf 8043744285419708792884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 828753596807315494) (lf 125908377182403) (lf 125908377182403)) (lf 136904835915977) (lf 85772107743243))) (node (node (node (lf 1351813) (lf 1053962166686400523) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 1053954470104891456) (lf 58827831861283) (lf 58827831861283)) (lf 5436465227) (lf 2039929)) (node (node (lf 3288604689) (lf 1026938372986011734) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 8412724220483030745172) (lf 12148170899) (lf 12148170899)) (lf 1549291054346977364) (lf 3178785)) (node (node (lf 1269787) (lf 1008916279237279788) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 909804097925365772) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504023779) (lf 3277145)) (node (node (lf 2886000675) (lf 954863182198341686) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 8191264189316566958122) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630361895557480490) (lf 918828887084204043))) (node (node (node (lf 10268844169) (lf 1026906487148806172) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 1026940568519524416) (lf 1417261) (lf 1417261)) (lf 12396644407632502292496) (lf 1810621)) (node (node (lf 1728659) (lf 810733699129049116) (lf 1728659) (lf 1728659)) (node (lf 12416622757) (lf 9150621008329054142554) (lf 12416622757) (lf 12416622757)) (lf 999920078253867210) (lf 3522861)) (node (node (lf 1279039888305635340) (lf 7527091336166825705524) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356228145) (lf 7305676349792728727578) (lf 35738356228145) (lf 35738356228145)) (lf 1603338648727093284) (lf 3424613)) (node (node (lf 12148056227) (lf 8043744286519220420662) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 8560199086184591867974) (lf 110514274869385) (lf 110514274869385)) (lf 15906480301) (lf 1116991671687872523)))) (node (node (node (node (lf 548871) (lf 125351036977163) (lf 548871) (lf 548871)) (node (lf 11879637157) (lf 981894682412531770) (lf 11879637157) (lf 11879637157)) (lf 120410416439491) (lf 2023651)) (node (node (lf 95118293049477) (lf 963872585039921210) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1117009269243183188) (lf 4228259887) (lf 4228259887)) (lf 48933972369477) (lf 3260681)) (node (node (lf 14295670941) (lf 8634031075386093895708) (lf 14295670941) (lf 14295670941)) (node (lf 66524279136309) (lf 7305604284502109274124) (lf 66524279136309) (lf 66524279136309)) (lf 123710025195735) (lf 3195205)) (node (node (lf 2214846487) (lf 918844287226576948) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 828752497295687716) (lf 14161633475) (lf 14161633475)) (lf 1108013067185963174) (lf 3539315))) (node (node (node (lf 2483101701) (lf 1008922871206674443) (lf 2483101701) (lf 2483101701)) (node (lf 15637815433) (lf 119860189937728) (lf 15637815433) (lf 15637815433)) (lf 1495239061920055308) (lf 7986798647)) (node (node (lf 1695889) (lf 128656283467882) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 9150548943038434689100) (lf 1450159) (lf 1450159)) (lf 135804653068487) (lf 3227927)) (node (node (lf 819738705199775878) (lf 837764092986343468) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414162721943142426) (lf 8191120057635816423436) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510288977) (lf 3244369)) (node (node (lf 88521223381137) (lf 9150566944242804670516) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377215173) (lf 882796792335859750) (lf 125908377215173) (lf 125908377215173)) (lf 15638241481) (lf 10201071623))) (node (node (node (lf 188423) (lf 1035951066443415563) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 1008922871206674496) (lf 129204361732267) (lf 129204361732267)) (lf 5302214727) (lf 8120901689)) (node (node (lf 10805715085) (lf 1117012564556841050) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 8634112170965712289876) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3326241)) (node (node (lf 85232590831888008332066826) (lf 8634031084182186917932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 6789140491931134230550) (lf 12685058221) (lf 12685058221)) (lf 15772475619) (lf 3440987)) (node (node (lf 15235063971) (lf 1026920777310011446) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511622) (lf 7453367412465659838520) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 129758144315562) (lf 1035922479140667403))) (node (node (node (lf 7379382255801213173892) (lf 1008900884732313644) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 1026943867054456896) (lf 26941055082509) (lf 26941055082509)) (lf 5839167571) (lf 2015422)) (node (node (lf 12013756563) (lf 7822239228152575868956) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 9150639026026098540640) (lf 34638441930775) (lf 34638441930775)) (lf 999919527894007962) (lf 3391797)) (node (node (lf 156132798865420) (lf 8264961099116549947444) (lf 156132798865420) (lf 156132798865420)) (node (lf 4362592305) (lf 828746999737548826) (lf 4362592305) (lf 4362592305)) (lf 9003074085041039229124) (lf 3359083)) (node (node (lf 12148121765) (lf 8634058111277509328950) (lf 12148121765) (lf 12148121765)) (lf 110514207752328) (lf 1933544) (lf 1008906378532012043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 1053952276450590778) (lf 11879637129) (lf 11879637129)) (lf 1053955576194228418) (lf 1859763)) (node (node (lf 918820095555379332) (lf 112160387203136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449468967) (lf 1008926176720978010) (lf 7449468967) (lf 7449468967)) (lf 186922882998340) (lf 3195149)) (node (node (lf 954862087519273106) (lf 9150593952646429409308) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 101717107974297) (lf 7453205258689818394636) (lf 101717107974297) (lf 101717107974297)) (lf 15101321431) (lf 3227975)) (node (node (lf 4228112411) (lf 1117002670831239220) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1044925280483475492) (lf 55531042086981) (lf 55531042086981)) (lf 1108012517094375590) (lf 3449251))) (node (node (node (lf 4630814725) (lf 1035945568885194763) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881714614408) (lf 128656283091008) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 121509793800333) (lf 16712130775)) (node (node (lf 1187857) (lf 1035940074682630220) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 9150593979034708475980) (lf 1450129) (lf 1450129)) (lf 999917328870719638) (lf 3195163)) (node (node (lf 10805780631) (lf 963864884029161516) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 7231952416195958210572) (lf 105015911276715) (lf 105015911276715)) (lf 123709958095008) (lf 3375445)) (node (node (lf 88521156264080) (lf 8634112153373526245428) (lf 88521156264080) (lf 88521156264080)) (node (lf 117111747289221) (lf 7453277332776530870314) (lf 117111747289221) (lf 117111747289221)) (lf 16712016073) (lf 85766202163211))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 1117009263874179136) (lf 102816082649251) (lf 102816082649251)) (lf 7449731143) (lf 136905708437688)) (node (node (lf 11879587985) (lf 1117015863091724384) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869924) (lf 8412724221582542372950) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1558295504352788506) (lf 3211559)) (node (node (lf 120409073868947) (lf 8634058105779951190060) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8191183113528157863958) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 3162463)) (node (node (lf 12013887651) (lf 918844287360794678) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 891813888671662136) (lf 127008023060679) (lf 127008023060679)) (lf 15906726117) (lf 98965106720820))) (node (node (node (lf 614411) (lf 98966247571508) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 1035953265466703936) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6107586579) (lf 991329)) (node (node (lf 14295441555) (lf 918820090991345692) (lf 14295441555) (lf 14295441555)) (node (lf 93696104730989123407855638) (lf 1103475376589717516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832853149) (lf 3522869)) (node (node (lf 10537361549) (lf 837768491032854580) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 6789149504627947126816) (lf 1597507) (lf 1597507)) (lf 9003074085041038983332) (lf 3506539)) (node (node (lf 15369412773) (lf 9150611981338590085174) (lf 15369412773) (lf 15369412773)) (lf 127556839309448) (lf 15839592624) (lf 1116994970222805003)))) (node (node (node (node (lf 1597573) (lf 125357748158475) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 9150548933142830039098) (lf 12416589989) (lf 12416589989)) (lf 1679437) (lf 2007269)) (node (node (lf 139275) (lf 123155503644736) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1117018065336205412) (lf 11745452199) (lf 11745452199)) (lf 1761367) (lf 3162383)) (node (node (lf 1237015) (lf 9150620974244193681436) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8560027917512914272268) (lf 12416622745) (lf 12416622745)) (lf 14967038159) (lf 3195211)) (node (node (lf 6375858207) (lf 7896161325630509187124) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 7231952430489609371686) (lf 117111478853827) (lf 117111478853827)) (lf 15638257893) (lf 3219847))) (node (node (node (lf 13221568645) (lf 1008926169741606923) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 981896874993221696) (lf 1400875) (lf 1400875)) (lf 1062970472097464460) (lf 2023607)) (node (node (lf 5435957261) (lf 1026937273474383956) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 9150639015030982262860) (lf 3959873587) (lf 3959873587)) (lf 53332287348821) (lf 3375389)) (node (node (lf 10805780617) (lf 1035922479140831276) (lf 10805780617) (lf 10805780617)) (node (lf 855787295844221098) (lf 8560117989505461846028) (lf 855787295844221098) (lf 855787295844221098)) (lf 1859683) (lf 3490133)) (node (node (lf 123156108083344) (lf 8486340043499488362550) (lf 123156108083344) (lf 123156108083344)) (node (lf 7822338331541218279556) (lf 882798991359115306) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 94567060209708))) (node (node (node (lf 1188959098322862084) (lf 1117019159478976523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981860438178) (lf 1035945568885194816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14966972615) (lf 2007261)) (node (node (lf 5570224147) (lf 774704902110019612) (lf 5570224147) (lf 5570224147)) (node (lf 12416622771) (lf 9150639020528540401750) (lf 12416622771) (lf 12416622771)) (lf 122610245066955) (lf 3375405)) (node (node (lf 981886983818403986) (lf 9150620983040286703660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325111) (lf 6789149501329412243482) (lf 12819325111) (lf 12819325111)) (lf 57731139018789) (lf 3342687)) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1044936275599753272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941709) (lf 954862082686615563))) (node (node (node (lf 42334217805837) (lf 963869286505037876) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1117019159478976576) (lf 103915728511117) (lf 103915728511117)) (lf 14295916691) (lf 3260675)) (node (node (lf 10537345157) (lf 1053928081825726492) (lf 10537345157) (lf 10537345157)) (node (lf 7010591510958326464662) (lf 6272523563778688778248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3391803)) (node (node (lf 121506572230797) (lf 954862082686713908) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 7453313356075991760928) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 954865381221597242) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99739700883462732043010058) (lf 811091) (lf 116553870213131))))) (node (node (node (node (node (lf 155653) (lf 123151745286151) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 1116994970222854202) (lf 15503646887) (lf 15503646887)) (lf 129206509478091) (lf 2007267)) (node (node (lf 86321394720901) (lf 109963377836086) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 963886881912307796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569875) (lf 3178761)) (node (node (lf 14295670937) (lf 9150503880653881835548) (lf 14295670937) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 1044909887320686600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 14832345229) (lf 1035926877187342388) (lf 14832345229) (lf 14832345229)) (node (lf 13624729795) (lf 7453232293481722200100) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 1597603) (lf 1117004865827602439) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 112163608428608) (lf 15637717129) (lf 15637717129)) (lf 1495239061920104516) (lf 8121147479)) (node (node (lf 81605370723245044590002182) (lf 116561655562324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8634031101774372962380) (lf 35737416622125) (lf 35737416622125)) (lf 52232641372183) (lf 3326223)) (node (node (lf 118207768879251) (lf 819749694476828716) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 7453250294686092181516) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018337) (lf 3539277)) (node (node (lf 10625756950164884652048) (lf 8265105214304626065460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747322053) (lf 8191183122324250886182) (lf 117111747322053) (lf 117111747322053)) (lf 16712016103) (lf 94568200896523))) (node (node (node (lf 1613957) (lf 1117012562409111563) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1117004865827602496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465223) (lf 8121147481)) (node (node (lf 5436088337) (lf 1035945572240769110) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 9150593983432754987092) (lf 12550856883) (lf 12550856883)) (lf 1549304248486510676) (lf 3211553)) (node (node (lf 50031738724379) (lf 1117002670294368300) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1044912086343942156) (lf 12685107381) (lf 12685107381)) (lf 15772459235) (lf 3342681)) (node (node (lf 11208532131) (lf 963870381587300406) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8560199070791429079082) (lf 1630279) (lf 1630279)) (lf 129207851638955) (lf 981879285827190828))) (node (node (node (lf 110511187435657) (lf 1116978479696379932) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 1035947767908483136) (lf 26941055131685) (lf 26941055131685)) (lf 1513262256791076880) (lf 134156258083004)) (node (node (lf 10403111059) (lf 7822230220953321111580) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 9150639022727563657306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999920078253867162) (lf 3178801)) (node (node (lf 156132798865434) (lf 7822239241346715402292) (lf 156132798865434) (lf 156132798865434)) (node (lf 35738356228129) (lf 7453250302382673575962) (lf 35738356228129) (lf 35738356228129)) (lf 128108474425541) (lf 3457381)) (node (node (lf 15369281699) (lf 8265105215404137693238) (lf 15369281699) (lf 15369281699)) (node (lf 128106595147913) (lf 909835983762571334) (lf 128106595147913) (lf 128106595147913)) (lf 1648378493627121710) (lf 100064618348598)))) (node (node (node (node (lf 286731) (lf 126450682822667) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 1008916280176803898) (lf 11208532105) (lf 11208532105)) (lf 129207314800843) (lf 2023635)) (node (node (lf 112711552835717) (lf 1008908581313708090) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 1008923977697722454) (lf 7449485359) (lf 7449485359)) (lf 1531272257522516036) (lf 3293449)) (node (node (lf 14295670917) (lf 9150539909450900865052) (lf 14295670917) (lf 14295670917)) (node (lf 66524816023607) (lf 7453178237092054122508) (lf 66524816023607) (lf 66524816023607)) (lf 123710025195727) (lf 3227973)) (node (node (lf 4228128799) (lf 954873084245606452) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8560118002699601379364) (lf 15235375299) (lf 15235375299)) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 4630585349) (lf 1035944469373550603) (lf 4630585349) (lf 4630585349)) (node (lf 15637880969) (lf 123158724870208) (lf 15637880969) (lf 15637880969)) (lf 121509793849541) (lf 7986667575)) (node (node (lf 1695879) (lf 136352864862328) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 9150566957436944203852) (lf 11879686289) (lf 11879686289)) (lf 122609976533143) (lf 3277079)) (node (node (lf 963853893275631750) (lf 109962706026540) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 8560054939110678544396) (lf 105016045559979) (lf 105016045559979)) (lf 53332287299617) (lf 3260753)) (node (node (lf 123705863938201) (lf 9150593965840568942644) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111478853765) (lf 7453376409769309945894) (lf 117111478853765) (lf 117111478853765)) (lf 1908965) (lf 10201071627))) (node (node (node (lf 319495) (lf 1053965465221333003) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 1026937269984591936) (lf 102815948431523) (lf 102815948431523)) (lf 6375989323) (lf 13872496543862660726840)) (node (node (lf 11879456909) (lf 1026943870544150624) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9150621005030519259220) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275530) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 9150539918246993887276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 7010501420816051503126) (lf 12685058205) (lf 12685058205)) (lf 15504007363) (lf 3473755)) (node (node (lf 11476983971) (lf 1035927976698970166) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 882806687403638840) (lf 118210990497987) (lf 118210990497987)) (lf 1062978719843958954) (lf 1053936877918584843))) (node (node (node (lf 106507) (lf 1026915283241828396) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 1035951066443415616) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6107603027) (lf 16510599358)) (node (node (lf 14161240211) (lf 8633895967397272535068) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 9150621013826612281444) (lf 31339772698647) (lf 31339772698647)) (lf 15101305051) (lf 3424565)) (node (node (lf 10805813403) (lf 8412535051706494795828) (lf 10805813403) (lf 10805813403)) (node (lf 4362592289) (lf 8191183115727181119514) (lf 4362592289) (lf 4362592289)) (lf 9003074085041039229092) (lf 3391851)) (node (node (lf 11611185285) (lf 9150566945342316298294) (lf 11611185285) (lf 11611185285)) (lf 1044945627757707400) (lf 15839592624) (lf 1116992772206690358)))) (node (node (node (node (lf 1106053) (lf 136347495432203) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 1117002671233892410) (lf 15637815463) (lf 15637815463)) (lf 1053962173398221003) (lf 1728691)) (node (node (lf 918828891648401540) (lf 116558433779776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 1117012567778066522) (lf 11879702699) (lf 11879702699)) (lf 14295916741) (lf 3244301)) (node (node (lf 954862087250788484) (lf 8634103132980131954716) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416639129) (lf 6272631652368769122316) (lf 12416639129) (lf 12416639129)) (lf 15101321423) (lf 3260743)) (node (node (lf 6375596059) (lf 8043699249423435006004) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 6789167522324991524902) (lf 55530505150469) (lf 55530505150469)) (lf 1908841) (lf 3506553))) (node (node (node (lf 9463472261) (lf 1053959967663112203) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279761125512) (lf 136352864600128) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1062970472097464516) (lf 16712130743)) (node (node (lf 1140957193) (lf 1117004867975446604) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (lf 1108007568553951382) (lf 3244315)) (node (node (lf 10268893321) (lf 981879282807078956) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 7453313345080875483148) (lf 105015911276699) (lf 105015911276699)) (lf 123709958095008) (lf 3391829)) (node (node (lf 1008894837687255184) (lf 9150620987438333214772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840311429) (lf 828755795830571050) (lf 125907840311429) (lf 125907840311429)) (lf 2040041) (lf 1008892084880637963))) (node (node (node (lf 1368199) (lf 1053967664244621323) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 981902372551442496) (lf 129204361715875) (lf 129204361715875)) (lf 7449862223) (lf 1121531563521933496)) (node (node (lf 792721505079361672) (lf 1117018062114979940) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169328549208114) (lf 9150593984532266614870) (lf 169328549208114) (lf 169328549208114)) (lf 12765570287405265141786) (lf 3326247)) (node (node (lf 102265051635858) (lf 9150566939844758159404) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244535) (lf 882787996242837526) (lf 35738356244535) (lf 35738356244535)) (lf 8634112179769926238370) (lf 3244383)) (node (node (lf 15235113123) (lf 954873084379824182) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 909828285167910968) (lf 127008023044291) (lf 127008023044291)) (lf 15906726093) (lf 98960341893131))) (node (node (node (lf 1155085) (lf 109963243618356) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1053967664244621376) (lf 97318390292645) (lf 97318390292645)) (lf 14430150867) (lf 991297)) (node (node (lf 12147990675) (lf 954848888547180572) (lf 12147990675) (lf 12147990675)) (node (lf 105015777091763) (lf 1103483074781839396) (lf 105015777091763) (lf 105015777091763)) (lf 15101305045) (lf 3359031)) (node (node (lf 12684861595) (lf 9150422829054728552500) (lf 12684861595) (lf 12684861595)) (node (lf 4765294659) (lf 747685504442744864) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3539307)) (node (node (lf 15369281669) (lf 9150620988537844842550) (lf 15369281669) (lf 15369281669)) (lf 1663051) (lf 974947) (lf 13422297095)))) (node (node (node (node (lf 1335431) (lf 136352864723064) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 9150593969139103825978) (lf 11879620745) (lf 11879620745)) (lf 44535388921925) (lf 2007253)) (node (node (lf 253963) (lf 125354526933056) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 1117019164847833190) (lf 12819226795) (lf 12819226795)) (lf 48934106587207) (lf 3211535)) (node (node (lf 10256632915856606773254) (lf 9150638988642703196188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 6272640659568023879692) (lf 16711622837) (lf 16711622837)) (lf 1008928926708973774) (lf 3375437)) (node (node (lf 1318945) (lf 8043735278220454035508) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 7305739406784581795878) (lf 125907571876035) (lf 125907571876035)) (lf 16712016103) (lf 3416479))) (node (node (node (lf 1155205) (lf 1026940568519524363) (lf 1155205) (lf 1155205)) (node (lf 58826892337187) (lf 1008918473160097856) (lf 58826892337187) (lf 58826892337187)) (lf 8707854107422429315212) (lf 16577781975)) (node (node (lf 2214731785) (lf 1035944472729141332) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 8412679184486756958292) (lf 12282405043) (lf 12282405043)) (lf 66526426882133) (lf 3440925)) (node (node (lf 12416458905) (lf 1053936877918748716) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844221082) (lf 7453340366678639755276) (lf 855787295844221082) (lf 855787295844221082)) (lf 6913040483) (lf 3539285)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 8560172049193664806954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 94562295316491))) (node (node (node (lf 1188959098322862084) (lf 1117021359509012586) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053944579064430763) (lf 1053959967663112256) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 122059683872966) (lf 2007229)) (node (node (lf 1237139) (lf 7822194192156302082076) (lf 1237139) (lf 1237139)) (node (lf 12685058227) (lf 8412724223781565628506) (lf 12685058227) (lf 12685058227)) (lf 122610245066907) (lf 3440941)) (node (node (lf 119859250946194) (lf 9150638997438796218412) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819325103) (lf 7453232287984164061210) (lf 12819325103) (lf 12819325103)) (lf 1603338648727339076) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 7896161326730020814902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489772093574) (lf 101162452451384) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941677) (lf 981883680853491723))) (node (node (node (lf 80999653353768227677749252) (lf 1008905282778824756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1117021358502264896) (lf 130304007577741) (lf 130304007577741)) (lf 14698602707) (lf 3318163)) (node (node (lf 12147990681) (lf 1116978477548437532) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651925158) (lf 8559919828922833928200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832803997) (lf 3440955)) (node (node (lf 10805813389) (lf 963869282075672628) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 8560118000500578123808) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 3342703)) (node (node (lf 10847144907794593103878) (lf 963872580610555962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99740291179273090748661770) (lf 811059) (lf 117656804573248))))) (node (node (node (node (node (lf 286725) (lf 123154362794048) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 954873084648259642) (lf 127005875298467) (lf 127005875298467)) (lf 129206375243971) (lf 2007251)) (node (node (lf 95118293082253) (lf 1116992773347541046) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 981901280421822548) (lf 1433647) (lf 1433647)) (lf 8043744303020015894674) (lf 3211529)) (node (node (lf 12147990661) (lf 8412670146501176623132) (lf 12147990661) (lf 12147990661)) (node (lf 1515577) (lf 6125012663782550487052) (lf 1515577) (lf 1515577)) (lf 12913153249393756454942) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 1053941275965259828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 7453250307880231714852) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3473779))) (node (node (node (lf 873787397950718084) (lf 1117004866834595916) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589961) (lf 116561655005248) (lf 12416589961) (lf 12416589961)) (lf 1495239061920104460) (lf 8121147447)) (node (node (lf 1187975) (lf 117661167190102) (lf 1187975) (lf 1187975)) (node (lf 1369129474381430800) (lf 9150539935839179931724) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 122609976631495) (lf 3162391)) (node (node (lf 118209782161559) (lf 7896026213243641315372) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629418) (lf 765688907835981836) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6510338129) (lf 3178833)) (node (node (lf 87046201075363972919820304) (lf 9150548929844295155764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 8560118003799113007142) (lf 125907840344261) (lf 125907840344261)) (lf 15638257865) (lf 100065759117323))) (node (node (node (lf 13221798021) (lf 1026943867054456839) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 963886874261880896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376005711) (lf 8121032793)) (node (node (lf 5436219409) (lf 1053959970750283862) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8634103163766457532500) (lf 12282388643) (lf 12282388643)) (lf 1549304248956297302) (lf 3244321)) (node (node (lf 50031738740763) (lf 9150503889449974857772) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 6789095455934860443670) (lf 12685107373) (lf 12685107373)) (lf 15369789635) (lf 3359067)) (node (node (lf 11476967587) (lf 981884780365217846) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 1044928579018358826) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 129758144512202) (lf 1008900883591462956))) (node (node (node (lf 13490069641) (lf 94568201060396) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 1053962166686400576) (lf 26941055131661) (lf 26941055131661)) (lf 1513262256791060496) (lf 16577716415)) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9150612004428334268512) (lf 1499191) (lf 1499191)) (lf 999920078253801626) (lf 3309873)) (node (node (lf 1279039888305635340) (lf 7896026217641687826484) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592313) (lf 8560054946807259938842) (lf 4362592313) (lf 4362592313)) (lf 125909316706469) (lf 3506533)) (node (node (lf 99517413499043) (lf 8486466144289054965814) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595131529) (lf 1044946171607187530) (lf 128106595131529) (lf 128106595131529)) (lf 1648378493358686254) (lf 100059853537291)))) (node (node (node (node (lf 548875) (lf 128651921014848) (lf 548875) (lf 548875)) (node (lf 15637733541) (lf 1026930678686318650) (lf 15637733541) (lf 15637733541)) (lf 129207314768067) (lf 2023603)) (node (node (lf 112711552966797) (lf 1116994972370796602) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 1026938376207237206) (lf 4228243499) (lf 4228243499)) (lf 186922882998354) (lf 3326217)) (node (node (lf 810733705035399300) (lf 9150548916650155622428) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 66524816023605) (lf 693631315811188748) (lf 66524816023605) (lf 66524816023605)) (lf 15101321435) (lf 3162439)) (node (node (lf 6375612447) (lf 1008916279774150708) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8560199067492894195748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076843046387410583718) (lf 3375481))) (node (node (node (lf 2483134469) (lf 1053958868151468043) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 125357748158528) (lf 828759099600830600) (lf 828759099600830600)) (lf 112713566560397) (lf 2040055)) (node (node (lf 1695919) (lf 1008918476918358092) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 8412724216084984234060) (lf 1450157) (lf 1450157)) (lf 135804653068439) (lf 3326231)) (node (node (lf 963870386017198214) (lf 918828887084367916) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105016045559963) (lf 765688909849247756) (lf 105016045559963) (lf 105016045559963)) (lf 123710025212065) (lf 3293521)) (node (node (lf 123705863938193) (lf 8634103146174271488052) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 8560199068592405823526) (lf 125907571875973) (lf 125907571875973)) (lf 16712016101) (lf 123155503644683))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 1035944469373550656) (lf 129204227498147) (lf 129204227498147)) (lf 7449731147) (lf 136905708437736)) (node (node (lf 10805715081) (lf 1035951069798908000) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 9150639019429028773972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558297154224275482) (lf 3309861)) (node (node (lf 102814874558611) (lf 8043744281021662281772) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 6789149499130388987926) (lf 12684992669) (lf 12684992669)) (lf 15504007331) (lf 3490139)) (node (node (lf 12013854883) (lf 1053942375476887606) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 882806687940509752) (lf 127007083520195) (lf 127007083520195)) (lf 129207784521898) (lf 1116987274648551468))) (node (node (node (lf 221195) (lf 1116987275789402156) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 1053965465221333056) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6107619411) (lf 1818814)) (node (node (lf 10537345171) (lf 9150404801462079504412) (lf 10537345171) (lf 10537345171)) (node (lf 34638307581975) (lf 9150639028225121796196) (lf 34638307581975) (lf 34638307581975)) (lf 14832853205) (lf 3473717)) (node (node (lf 88521223397517) (lf 8486322028001467220020) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543153) (lf 7453376403172240179226) (lf 4362543153) (lf 4362543153)) (lf 9003056068993060733092) (lf 3441003)) (node (node (lf 15369347237) (lf 8634085132875273601078) (lf 15369347237) (lf 15369347237)) (lf 1044945627757707400) (lf 1933488) (lf 102258876825611)))) (node (node (node (node (lf 1204357) (lf 123158724870151) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 9150503897146556252218) (lf 15637880999) (lf 15637880999)) (lf 1053962173263995074) (lf 1108019663920054450)) (node (node (lf 918828892453732493) (lf 117657945423936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 1026943873765376096) (lf 11879702695) (lf 11879702695)) (lf 14832804037) (lf 3260685)) (node (node (lf 954862087519223940) (lf 9150611967044938924060) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622839) (lf 6789140486433576091660) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 3342663)) (node (node (lf 4228112407) (lf 8633995059783214399540) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918561476612) (lf 6789194543922755797030) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66527500755045) (lf 3539321))) (node (node (node (lf 1122437) (lf 1117010364392734806) (lf 1122437) (lf 1122437)) (node (lf 1044936280432230536) (lf 954875276826345536) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 990904631520952460) (lf 2023655)) (node (node (lf 2214731789) (lf 963886878691082324) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 8634112166567665778764) (lf 3691421747) (lf 3691421747)) (lf 1108003719927611542) (lf 3277083)) (node (node (lf 12416393367) (lf 1008900880973955116) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 828739302619283468) (lf 105015911211163) (lf 105015911211163)) (lf 15101313184) (lf 3424597)) (node (node (lf 123156108116120) (lf 9150639001836842729524) (lf 123156108116120) (lf 123156108116120)) (node (lf 125908377182341) (lf 8560118005998136262698) (lf 125908377182341) (lf 125908377182341)) (lf 1908937) (lf 1116978477548142603))) (node (node (node (lf 1630343) (lf 1117018059967332363) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 1008923970718318656) (lf 129205167022243) (lf 129205167022243)) (lf 13893198023) (lf 136905574121656)) (node (node (lf 1204243) (lf 1117019161626607718) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 9150611998930776129622) (lf 169328347856932) (lf 169328347856932)) (lf 122610379350219) (lf 3162411)) (node (node (lf 119857237680274) (lf 9150593961442522431532) (lf 119857237680274) (lf 119857237680274)) (node (lf 35738356211759) (lf 6272613645666841002010) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 3277151)) (node (node (lf 8338730055520019054755) (lf 1117002670965456950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 909828285704781880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906726061) (lf 109963242799115))) (node (node (node (lf 42333143965709) (lf 918833290231250996) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511147) (lf 1117018059967332416) (lf 103915728511147) (lf 103915728511147)) (lf 14698586323) (lf 794689)) (node (node (lf 14295474323) (lf 1008892084880932892) (lf 14295474323) (lf 14295474323)) (node (lf 101717107957911) (lf 1103489671851704356) (lf 101717107957911) (lf 101717107957911)) (lf 15101305037) (lf 3522871)) (node (node (lf 14832345243) (lf 109963242897460) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 7453250305681208459296) (lf 5033730115) (lf 5033730115)) (lf 61029942616135) (lf 3162479)) (node (node (lf 125906229502117) (lf 9150639002936354357302) (lf 125906229502117) (lf 125906229502117)) (lf 58829979623499) (lf 974931) (lf 13422878784)))) (node (node (node (node (lf 1597575) (lf 136352864600075) (lf 1597575) (lf 1597575)) (node (lf 15637815461) (lf 9150611983537613340730) (lf 15637815461) (lf 15637815461)) (lf 44535388921869) (lf 2007221)) (node (node (lf 385035) (lf 126454038577216) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 1117021363871088746) (lf 12819226791) (lf 12819226791)) (lf 52232775721031) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 810742495222071340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622809) (lf 6789149493632830849036) (lf 16711622809) (lf 16711622809)) (lf 1843297) (lf 3440973)) (node (node (lf 35736342749213) (lf 8265096207105371308084) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289283) (lf 7453313359374526644262) (lf 117111747289283) (lf 117111747289283)) (lf 15638257865) (lf 3383707))) (node (node (node (lf 11074117765) (lf 1035947767908483083) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1026932871938015296) (lf 58827831877675) (lf 58827831877675)) (lf 1062970472097415308) (lf 16577781943)) (node (node (lf 3288473609) (lf 1117009266021957716) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 9150548947436481200212) (lf 12550840499) (lf 12550840499)) (lf 66526963769431) (lf 3490077)) (node (node (lf 12416393353) (lf 1116987273641459756) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844155546) (lf 7453376395475658784780) (lf 855787295844155546) (lf 855787295844155546)) (lf 7181475939) (lf 3178841)) (node (node (lf 2617548835) (lf 109963377115190) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 909820588586516522) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545429098570) (lf 109962706608172))) (node (node (node (lf 145136608681990) (lf 1117021358502264843) (lf 145136608681990) (lf 145136608681990)) (node (lf 1053944578930204834) (lf 1117010363385823296) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12396644407632502292496) (lf 1941725)) (node (node (lf 1269907) (lf 8633850931400998748188) (lf 1269907) (lf 1269907)) (node (lf 12148170917) (lf 9150593986731289870426) (lf 12148170917) (lf 12148170917)) (lf 122610245001371) (lf 3457325)) (node (node (lf 1286173) (lf 819754092523339828) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 6494019610548032061466) (lf 12819292335) (lf 12819292335)) (lf 1603338648727339044) (lf 3375461)) (node (node (lf 10773348927598900822020) (lf 8634031089679745056822) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 8560199085085080240196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 1026919677798285323))) (node (node (node (lf 81000833945388945089052676) (lf 1026919681288339508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 981896882375311436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134467) (lf 3350935)) (node (node (lf 14295474329) (lf 1008916278163537948) (lf 14295474329) (lf 14295474329)) (node (lf 9076653869361651925142) (lf 6272586614173472079880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738461) (lf 3473723)) (node (node (lf 12684894365) (lf 981883680853590068) (lf 12684894365) (lf 12684894365)) (node (lf 13624713411) (lf 1044923081460219936) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 3482023)) (node (node (lf 12282290339) (lf 981886979388473402) (lf 12282290339) (lf 12282290339)) (lf 99740291233317385855918090) (lf 679987) (lf 117653516058635))))))
set_option maxRecDepth 524288 in
private def p26047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x692672c02d1975338e01283bc99c318643324ca18d36328266fc7030c01337601081fa8d6b047c35a814a8b9b17342a2855303f5336e1be83de99b313ec3324cd7983607ea66ac0bf1841334e33d86e899a318e43344ccf86fa0f841df4ccd83020242661c5db0cc932fe3448c9899531a1464c4ca386fa0ef264ec37d077d32561b8805a989b0e0c1c0861698431124230479f8c721e6e28986688f33151c013479382fa330a181c64105f90bee17d860f06051e363448cba80bf012402f478b809232a23c4c05718411e16063846083cf04040f3477f8182117a3bec44719291dee0c58c9c8ef301b4651414980de0522040c06d0101091e0388246829701bc0a5414d80de05321e4c04f079101f6036807c87fb01cc1fe43c7809e0f1a1e5c04f0795047e025811e8243012c09043fb80e60fea1ffc07307fd01fe036807e810701b404147778c3232fa3b1c7930f091d763c987628e831e343a046cd8f1a1b3234dc7990d351c663cc87768e0f1e6438c47038e0e1c0a379c7070de51b8e38386e28d831c1c360474f8eba1d3a39dc75d0e751c8e3ae87228d7f1d7435f47718efe1dc2390c77f0e411d963bf87648cf71e7c33d476b8f3e1daa382c7050ef91d6e382875a8e8b1c143a247318e0a1cc23acc7590ef51b3e3ac86ce8eaf1de43ab47438ef21d0a364c7790d9119e63cd86788e171e6c38546018f1618023c3c7890c011e063c386008cf71e0430040138cf6004a33cc6790025016e05e804900b5047606c804b0239194e3198652986f010c61b456d8c3615b2104c0550411193e30c864e87b3015c1ec412f80a604ba098c053026101ae028806a825b014c096456b8c3615aa2b9c61b0ae515be30d856e8ae3186c2b844998c3a1262172c61f05c9195630c865487b7015c1ed43dd80ae0f721ebc05707ad307e3188c4c9833187c60f4bef870a30620d1c05517dd016e0d1805a98eb014c0998c74995314b46544ccb8aa2009a664c0dd0257014c0954cc78baa1992662c6ef0dbf1dfc36f4cc3819606ca660c6610be532fe319864e997b178c21a405f817e017a231c72708c532ee024805a87bf015c1ef46b18f321ac265cc0df004d32de01283c08d430f4c25b41fd809a07f2052c6a1014932d615580b0996716dc2f94cb18e1e1a12657c7110e371e6c38d4cad852a02c2655c2b101611b9e05286e7023d32a602f8ca7990a06a202ec04900120172652c0d30a71327e64f8418994700a40404ca18e4e118264fc01f01611a9635280a4993b012408f4c058a5230123cec6890e551a6e34d80a48f071e743c18600992f012464b4c9b817a3266024805e992f00ac02d4c958a52119263bc0a518ee06a235ac6ab0d691a7600980a50d3a19e236cc7590db11c363c6870c8e2f1c1438b4c05814a1194602869a834732140d14c938d121a52648c46f0a06133a122c07104891bee3ce86fa991f1cc43828698991b23ec33a891c8cff19fc39847498f3a1d22351c6a301491cd63ce873499170ae416a4c8985720ca2643c2b905a531f60658c7c9903032464046d78f321b5a642c6c70d131e3434446e58dca0a9a37cc79f0df1309e01b8c268d271e6c3494c838abe31ce3008c730ebd320601a80908cff029433f86a48d3f1a7c05247138f1a1c4a63fc17d03651aae3c686aa8dcf1aac3c6869e8cfb19f43734c7d82fa31b2353c7990d4d31be02d80a518de1a1235bc7790d6d31ee38786c2823b064408e4c79853e0c02368c7990da11ace3cd86b28e1f1e64387469d8f361a7263bcc6f0d8531d606e812a98e71e7c3c0476d8f3a1db2638c29d04b931be3cc869a98db00f404846f78c3a0e9427d84988d031a0437b4c6598ca1be2329c61d0ca531ae0e781d10c2d31a6093830082cb05140b246eb8f3a1baa633cc1b004d1bd63cf86f498cb1e7c3744c6388da123a629c6190c5e314a3c2c7850c011cde3c987368e8f18bc33546518c3216d432846838d061d1c2664c61899e0ca462fc74f0eba1c0262ec5b50bd5316e24684cd18b31ccc62bc79f0e8d313630c8c4c98ab1864629c5b50c9d314630c85b30c9d313e300874b0f261e12626c59d0c9d312e623861698931af4376c7930dd9311e01080230aa9311627f8089035e061a621c29d04b1310614d825a987f11ac2464c3d802e008c1dd4c3b867a0d040e38c39853a096a61bc2df01c2043a25cc385097130d622b8385083130ce0998c3181ba043a617c347068130b631c84b69857116c256851c9853015c1ec863d07ad309e02880cf027601aa612c009000a000422284a3078e047c611c7150d5b1de43564c2187b215fe2bf85810c2d307e1a282bf05c930760568026983707240e586169833015c22b83d6982f116420c4c1581c6121a609c4f70875304630586110969303e31c8ad48ea71e643a94c0d826603740884c0b89ee10fa604c93f068e281232bc6190cad301e30c862f0ca530163cc872683cf03c40f380268973115c20844b3897218342594c038c3e07cc2b9452f836a14bc33241f988fe120430a860705ca07a60fc81e9004d300627f866497ff073412c47618f3a1d825fec6070bc62fee27b866497f318543068315040a0c025fbc3f709a52fd6076815697e711e423d802697e30aec1aa832697df073414d820897db140c5f5c46f09992fa651484bf1459) (q (ReplayFast.packedGroup 6 0x37409a81109cc311dc2724e5f8c2e3134620c54f004d0fee1bb841d07f514460d68d670a2204b20e6c1cd1881397631c84b098ff032c63f4e5b9a560d826b9c34b1ae5101e2ea8551080e171a70fc4f9069e392a699c01b06fe383415e8e1e85ef037417b8d329cb3396452584bd14e1396625d84bf14a507160e282089caf094413f4e2180820242366c03b07ce01aa34ac57d1c41077634a86cd03b936d62898e008da711b424641fd8da607f236cc4df02ad091612286d91b692c860368073164139560cc84a5023d394e05e8cba9c8f13c421d46799c8e201a0e1c071038619e2728c26b0101393e11f8bf09c9b076c16c8dd90ac5392e2ee86649c9318bc32740538c76014a679ccf3192d391e33a884e9c8b150c2b64e438c22182c25b4c018c3e30022c8c5910c1616326eec61b1bb9390620485c69c7f178c047843e9c7b02b400f8e349c770dec1fd46e783221b9a71cc2290bdd204e3398677102538de0ed85629c6b176c2e88412873300b465d83990e161a1a719c53d0ab9350e6a1807e9c6317843324e2f99a60b4a716cd751b1538ae18f8c069c530d143324c01869a300202ac4f30cc9014e02a805306b60b141824d738bc207dc6b982e480bb1a2c38a805d078d389e32083889c4b098412d82c51c470d1c19e4e21852607f270fc115021e13f424c478d8f1a1caa70ec035019201aa70dcc1d07b138662178e1786fe104270ac5170261384e31d866a86c70d8c1534e1186923002707c0cb02de0242706c47f1c170e3430b4e09826604b2703c4df097138163b8874c9c07351460947978ed61ba22acc6e90de619ec3cb85590c99380631b86689bff11d46fec6410c2d37ee31a83170ca137e629f855c9bef190425a45f78bee17e46e74df58e461d9a6f9c641096137c61ce83af004d37be02080989bdb2e545cf85bd175137ae29f855f1aeb35d43b44b8380d208e2175c2eb170537a631b866a9bcf0d4c3354de58dfa0ca26f1c3931bc31e1c6efc73b091937762ec86649bb7157c6ecc7650ddd1b9615b82d48d4318f4350444f889e1b926ebc53f0abd37561fb84cc9ba714fc11f8dd187ee170a6e7c48f1b9b0b546e5c6f30e7937262378bf69b8f14043364dc5863e36f26e1c7650ab9370611f814516cd1de60148cbb19261de26dfc5130a6d36f631986509b77010404a4db983a6075430b4db78c2e07541a04db580e20a243514d1b86fa346a373c0d90dcd36ce06980b09b630a5413a8daf838e09626d6c47d101936ae29f85609a7f34fc1e34da98b9e17542084da78052107c03f4da587ee2c326d1c513096905260c880d90291368602b8d9f88b602c26cec5d90ad5366e14e80b09b3303ac19a851702b9365e075815c8dcf012c3734d95808e009a132c54d0c7e185a123c2890382099412343c988a615dc1e44d9381ca04c21eec45b07b9212e22b884a9b230cdc14e83609b1f0cdc621427d84fa033404a4d8d89ea14e26c5c53d0abd362623584bb091d320e29e8c829b0f13d43324d8589ea12626c1c47d09c9046606f81548227046400b81129b0318442b54d7f88ee1bda6bec50d082535ee23b84989af31744332484b870a0f621e1c84b08510ee61dc801b078535de020842f06fe0eea6bac6f305a535ce30985709ae31cd43b0855d0bf612326b7c5ab0ad535b632082fe9ad71dac36d4d69876215c26accc65191532ae2a285c690b713cc406485380d20fca425c76b0e3920fe3208127096920360a884e48f97152401347998a921e623d0c47709c513561548caa84df20fc6ac884b0a2a13543a6877110a61b7c3d0806d00e217bc151880d10b619ac14c80b1056209bc3e5485b8c5e35a241fc6690c5e20fc42d482d868e199226acd591096135441685309ad319d442d4d67835e02c241fc675101920ce06981b282cf1b040b3819d0a69135603780730a02143c289883f106611bc26a4d658dc609c26b1c32f0cc920b6037807309da13d441f8d4f1059358630285c69abf1be435d4d5d84a217226adc7210e99356633b880c9aaf0ae41954d55838e096a42cc07300e2354a429c07300e217642e8885310b2354e29f85c29aa3067429c4d4f88da134a227c073089e1a6a6a6c0cb0161352e33086630869352627884e89a8f01040494d45882a10641bf8c0a9a871a4c3884d418a96171a69fccb1197534f65a1857d167d34ee01a80929a7311f42714d3781ca055221ec5e30879137626e8bf499ef18e4335407d80fa33dc0d24d3581d60afc0aa4d33826e04aa678c0df02da05520acc37d095a33c2076c15502b203b42714ccb8aa6332a698c5550c2d34be33085ea9a5b13f43324d2b8c7619a21c4c389070e185a694c34d05c9349e27b84349a4b144c2984d2388ea126213dc27b03063202690c7630e96133268fc5150cd12dc615e82e496df2dc42be8b6e9a3b116c1ef4d1b87c20f6268cc4470d35345e14c83609a2b18e4289866c9a2700a42118cbb1a23324c03f4d0f826e043a686c5450ad5342e2e885ca98ff04cc63f4d0980a602c2683c0b51a0b00a465d4d0388921a6a680c111023203841724cff88ea1bda67ec52d08bd33ee1ba83c699f303740984cf78d261b1264ccc990f3a117a67ac52d193233ce64281a499e3116c1eb4cef85720c9a676c3710f1533ae211807e99d311ac6694ce78a5a) (ReplayFast.packedGroup 6 0x32aa042c29b17fd00362e8800c802b1834335400d810a01bc0368073001a2c340388b25002a177404e80af04ba0cdc337409d802a021400683870f7209c404e83c900da01c40398b250bba07342ec806f161a197c05380a904b6097400c81c7066e1dd458c882105661dcc6b382a6870f1774037806d00e62c340388b25004a363c337409d810a003400a809d00da02140388073001a2c942ee806f161a005432f80a904b60974010833702ae138c306866c813b01cc036806f161a197c04e8b3f0792008c1c384e302ad0f260368073013a0f2459f43ed84b60a542f843c980ae01b40388073164a028465685f0814316842db83d8813b01b40388073164a17740e683c5164201cc0368d3d04de16842c8409b8b6e2d02006c7b90bba02143e1841b00da01c42ec800d01560274209802500360dfc1c281fb162a1b84007c06707d900362ec87b9002a177404287c30836197c04d800f001a000c03680710142102c2138457165e2c8c2708b150f9a2bec65d86850e1e1b441e48695165a083c58e44e180da01c4593806f16122cac0b68b110a6a14a43e481db1091109e042807100da197c3dc87c3083600542ee80a1081638f42ec8413004a006c05881fb162a0aac37085b70be1102e037806d039a102c057845704b6097401281d5082e05442728b07161e2c2c306884c8817105420980250716203412f40a1884e1ee4042801500da01c459587c30836102c00d841308ae2c8c050803715f5102e042806d00e21ee400a85dd0bb201bc5848b2b0f86106c32f86e308ae2c8c0508afb01be043c0ab811700d2138420583bd09311f3611287c1843a17c2116c227045a17c2050c09b0006028465d46e380da01c42ec87b908260094011837f070a07ec58a86e107da01a408746e19036076c3e040a1801e028403680710d0a1c3c1e3849f1651109e3dc80150bba109c3e1841b04b6097401284170a4f197c334866f0c1a0cdc2724427853a19ba042c7b9002a1b8c370865f019614d406480cd015209c42ee87c3083601cc03680710bb21f34042842717862efc5bb85290f921f7c42444278bb202a4138865f039a096c12e8025038e1dd441082a780e601b43e1871d084e1b6c2ec8071054e149c3e4882310912086037807300e2315c3b588590b8620f42fd84d28f9b026c001807300e2026400c825b17862c0c5df8b770f1a1df23bac15109cd1b8e3dc80150f86106c32f86e101561054209801b071613942ee817301311b863e1841b0bba00f404a45e98cc2197c0a8858d89ca18541a043ed8b6e0fb2138c7c30cbe01cc03680710f9a176442a81db04e21b6c3708c570e4610a41c88393105e027c410849908ea11dc41543dd80de01c46ab409f8cbe14c204ec0a90156096c0128412802b1ee43e1865f00de01cc03680710a0200543e685d910aa076c13886db0dc2315c39184d10852210c1c883931af620ba00ac7b90f86106c001809d00de01cc03680710bba027c1ee8b65164a005401f809504fa026470780c91766057c371401580e601c40368b250bb21f0c2ee841b170e16342f480cd04fa2f146dd8015006a2ee42ad881b07da0aac6cf458d8bba1632371cb77192a2c0a2c6c07300e22ecc0368b25013602742c680cb01922efc5bb8b0319da2f022c6c07100e62e1c0368b2500de2d943e1841b0136000c04e8097012a057c0b7803516ee2c0c679867700b50f7604f87b90a0217740e683dd0152096c12e8019004a071c15982a781561764037807300da0a9c5908b0d16320cdc3b980cf046616842db826f07b234f2153c0ab0bb21f0c20d806f00e6032404c82a716ba08cc2d085b704de0f645b743dd8f7217740e6809f0dc60f740368073039a2c842f4829516822d0c12d8579003a07541378cad08b616321eecb2107ba17c23b9c07300da2cf45988b1306d220d43de43dd80da01cc2d085b704de34f402b83dd08b612ac6cd866a8dc707342ec85010f86106c3308097012a006401a803f04be096c14e8295054e0cf4307866a854f0544037807300e208cc2d085b504de15042e187750ee61b8c3a7883b09a219d4422409f8f721f0c2ee841b0cc2026c001809f00de01b4038845908261054012801b071a0e1426f8d651612025413e80cb01922d7c5ab8aff19761a3433e8371054d3596037806d039a097c12d80a9053a025419e8b0f16162c1c307884d8afa164c13747cd8bba1f3241dc06d00e21ef4411880a906b076c405482b80e620d45f688429047076c13848218f86197c039806d00e221342eb85d30f9221240ed82710db61b8462b872308520e441c9882b093201bc039846908ee134c41d47e182a239823e1c5d90f86176c41047c38bb61f0a3efc85903b635943ba47c38bba01b403887c30ba2076c41182711ad621623edc2c505f91f666f98c748f7317443f085d90fbe21643b9872300e601b42ed87d9085217743dc80710eea1b8c3ed855b04e11f6e2ec87df0ba21f8442c876f0eba14fc2ed87d90aba1dcc3a7865f00de01cc1c883930fb61264234847709a61f7273ac3531c2533360658ccc9ce715142e9856c9b5336a42e44e71857e0d1419e4e6f8c7211f428b84b09cdb145c6c14e6b8086045a734c3931b5509d61a08275187521d6448830f10e9399e32084ad0601399629684649a77032469d4e63806e))) (q (q (ReplayFast.packedGroup 6 0x33a633a8a9e996b24fc49d8925126621343138541056e33a262ec541159516a62d48e48978314f43158acb856e334c42a4ac78a822ade15b862b0cf52ac633786690c1a180c6b184e4954b0acc2f94a798a6232523e5c5730ada0ed43e54a43856e0b4a4f7cdd905b127662d685f29233184c61d490b8c7e0c02484c9f111da255a483c2b30161240e1a481511d1123ce29f88fa91d702245e0818691bf07343ed46498c92157a2cec59d0ca923761598cb4905709a46a9432f8b3e17aa16acd131c022ecc1978e8b05aa20ac46e890b121223ac47a890711ca076c2a089150dde1d942af859716462432415cd131d160b545d98e011056237c4a58aa51596277c5638a5103b601ec29e89150dde1d9436f855f04e6165474348df9766237c52689311386076c15b89030dde0b4c183830b180e294a46fcbb30cea237c47981db12061bbc48a8c5d13c1245615b830905a5240e29f876511f7395c2af48f398ba2532476c2b70612076c16948df98ba2b22415ce8b05aa25ec33a8c5d13410b56689832f1766380416a882b11e6240c46f891911da245447d839303b614f415b8309124335d42b048f397660cbc47989d90a7e24841c98ea30cd21884317863911de243c15b846b0f0127661978c5d122d2486591890491e719d447c88db11d323cc74c88e890570cbc471867518ba239a197c4f306922c7216ace011a260fd449082d5065e290c49e8a7514f20e4c0ed807b0a7a1c7e2148df50ac10cbe1fa8bb314e619dc74f832f072620ac03d8e93085213b438f89ef0dda2152415cc5d12b90cbe5d98e0113b22adc55d8ab1056e2154315853d105613b4379860119c211a41974e9f98ba2bba539c64314e619d46558a43127a13b4607c39300f63a4a539c67514e90b5668989211766363c1fa8a73181e0b5449383931d461bbc39c84910bfe11ac73782d703b624ca493cb2314890b565d98d8f1d3e0e4c75186ef0e7212442ff846b1cde0b5416b830903b6249a751c7651d493a7e29f8bb31c023a7c0ed8b231d43276c7078ab9056e0c2431582d30dd219ec235879f15553a7e62e8946865f0cbc2724c0f87ea344c5d9892114e6303c5918a76981f0fd47008bb31a2624845398e911d3e01ec62e89979d1e2bb44f98c0f0a8218ac15b86e509da265a74fcb2312b13a465918ab49cf318bc6284a739c0219d473c84ed135e14fc52083931d2601ec49d89250b2e21346ec8df8948329044e0892f1367165c42681db1bb526be4e58939147e29cc15b8627109a01ec2a089978dd21bc433d86bf1d21248670083f51d3e265c49089af13660e4c03d853d08521c7c3ae855d0b2a165c72489b69d3f38041fa8e9d1d3e3a841c98ea300f610a438f875d1d4b395c6fc4ea398ba248a750cc5d13313a7e62e89b09d3b19d44bc8983123e261403d83930b2e10a46fa8df89d3700fc04c4e9983b60adc74bc30b1aea39a274ac2b706160b4a705c38b1c153a4e214871f0e4a1cdc36084911d2305a4234814309c93a3e4f9830914ed3a3625e84c115a53a2e2d685ea9d13139430386649d0f0a8c2f943c3924626c41e189989d0b18fc3ed43c380f60e4c1e18d529d070e341bf8e818b5a15aa73fc03f012539f6339867511ed39ee6ec82d6981f19dc57489f10a8218ac15b83090dca1ba433d846b181e19a273cc6730cea272453682b70c4e21342a086e90cf611ac6688a569cef1d9c3b486f30e7639dc16b483d861e20f273bc5ff0921395e2ca85ea89271cec2494e51871a1552655ccab108719cc4214e3f922619dc47e4e3d8a561092707ca450cee2aca706c57905e137fe11c8df39a760a126ddc5430b3215b26d6c2af0be5367e1c98c3e9b1f0e1422b84129abf05a46af83dc8fb31f642594d6b8c72185a6b2c1a1119934f631e85929a270abc2f74cb989320dfc65c4cf582ae02ac01184188a6733c42994c5f98be0caa679c835109133b627b853099d718cc62a4b5794d229ec5388a5f13a211b45ab4cad856e313a655ca7d0cee2baa64acc95194319cc33a8980992b26b433b898898b326dc33a898697ff372c2464bc5861e0c2c4e540ad803e02b25e1c47f004d2f060d58114815b02b420c4bbf871a10625d9c35b17652ee626a85ee976718ec3384b8798ca33ba5bbc73b0ecd2dbe31b859296bf0bfc5aec0e502ad2d5e5f682b70a82313a5a1c7910dd61cd416a85ff091d2cfe7068418965f07bc2b94b2b897e2a12594c027059a2c9e2408616964718bc3344b2188da353c62c848c963b2c4c3344b15818e3282589c6030cc92c4667c81409607355c6328c8695ff1d8c3b785c295f7071c2b845a38b26162c2d183d6916f0c1c328485586121b92426c30b0dc9212656286751495210e33a8a6e907b0c2c4e7483b98920b6241ac6770ce6294a417c5ad0ae520ae317866c9043130425d8a90903716b42b6480d897e22da3f0c5b708151f7e30d86648f9b130425d89a68f9313044c9407d816e01f23e1c0c119e91e2e060878a8f0b0304732405d818201721b1c28b06c51df623e883e8eeb02f40d2477388921e12371c5d71cad1b8606981ba838700bc728404d809a070a368c61d1bfd138605d8cea884f0a646d9440b8bb617ca1fdc0bb1a250f26062877c870f13bc3f042a788860fea14dc4ff1c7d09c62798dac814f15f4137409d8ba6) (ReplayFast.packedGroup 6 0x3afc4388873061a22024b2c9a112f60c344b24a899d3e3a92410ca8910422cac5454253803a075c12980b095132a2454c84bd15193afe7538ea9114502b605684349d7b105475dc45916453ae61a484fd1bb921ee43e84bf10f53ade25f88a69d6b11d46b54eb386923ab40138eb1829e30e2757c3491d32053c1a4812d1d45237e055851c82730d6c31d8ea3067604e446f4ead85960b340134eab8c4e18944e24ea9861e0c244434ea786160c3c4414ea593e20c2453849e58c4a189c4f24ea3858a0d6c31d8e3f06093a86057851c9d03176474049198ad624642b94e9f86160c3c4e44e9d8c36177c7084e99858a0d6c19e4e93858a0d6c19d4e918b5e195272fc0270596397a744c16d02ad35ee0568e5d164609d465549ef8bba20b213acb2304e923ce2778d7a91b7076c4f745e98762126213ac0ad1cba17a446d86690c1e09d405688f301fe3a1e4698677114530264aa8a6911da27b2484c90914e123ce20b802302ae2bec1bf838b004a23cc61c48db992a17a413a80ad0bb6187427d8665105a2a0474283f5176605c419188db0cee274460482b703b632d43a5866917da18e452f48db8bb629c44ab88db13e13a1656f867714d13a0e31f854f0c2d09d605682751cba325271fc1cd067530e61a08c39067909d605682751cba39f407f8ddf8cea26ce339889a84eb2bec2f48275082e008c0af841502ae0dfc1c58025015a02bc12d86690c1e0d04479c663093109d60568ddf015a13ec2ed82750a7e18747008bb3105a19d43398a6d126e26cc4e4427582be17a40568e3f082e008c1c6837f02ae23cc2ee83471cba19a42f7860f04ea15c45204e5d89ea14c2479ce3f082e008c0af841502ae0094057825b0cd22a0430783410cc623ca71fc0ad1bbe38365408a409bbf13ec2984cb58dda0b5a558c4ef08ee12641bf80450779244e33b8912905f17640ec882e94f315240f2856c91d317642a185990ad517a654080ad0bd213bc2ed8ab08bd302b41c384ef0bd214c471f80ad08ee13bc65a853f11d217a453c83f51c1a29146ef893e9c1b02b423b84ef0a6232d429f88e90bd229e41fa867712ae2acc6efc1db00f61c7c6bac391093132d605684ef0bd214c40b84c2f8c7a185a16ac31505a927be4f78daa91e714c452045e9815a13bc29888e911e619d452086731c022ecc49b8a6d0bd22722479c0ad09de29e2474c5dd015a13bc30e882c82cf176474140ad815a059c4748b23159d23a60b380ad0f0f19d452841679646059a340c8e904b5059e0568cb511e6294c54080ad1766270c15b8e01149e15041858167149a165c3138a4907ea19a4337863906a6291c23787870c0219ec3a786810f1e133417984a10c9923ce5408cb5015a059c61748db83b6236c4794c2f97660fd4334860f0c4218e433a8ac11592278455f853f056e0c2423787870c021d8c3a786f30ede134c1698d530286076c11d8c2f129935c61578284996b1634056cb23196a33b40564cb582ce105420b80af0cd20094011860f15f6096c65a80ac963b0adc71740ad995602b46768b1c99eb37e46ef8766963b059c0568415082e02bc012802315f6096c58e4cb58a62198c27c8157068132b61c98d74991b11b4607c46b15a12c7604f86690c1e2c740ab834116af198c2984b1d869213e458e4afb8bba344a056c0ad150317647454a73860e165432b40ad99a202b20b8cae70cee29da056c16702e226bc05685db176602ac33485ef0bd6180c7088229045606e467c8141022502b620c837f004a176c056866f0cd20d74307860304b602c47088cf50bde0d040668663087d26be2ed8d1282e32ecc700816707ea105420b80af0cd22c8c012860f0c4218e464a81710cc2177412d8341028629cc29f89af15022d5c33b8adf13e211b46568d4e950319cc33a84bd14ad26be4d78b571c1e19dc1c98b2115bd26be339867514c226bc51e4a7394822b9c33b8b56948319cc33a8a6a935f0e4c590417182ce105420b8023004a006c2f785eb015e0abc12d822904562ecc33486390262183c08b81150692050458e8171068120ae39087711cd220ac21449978b421622493c393150123a62a48afa91cb0e4c6b842d5840a3a12151c06907e1059e16a85dd0bb2176c0b38e0117662c8c1e182a311ca1c9448642a39c0216343928acd13c22a9c4a68ac914a6076c03d89150dde1d9415185951b151c9633a8931149a293c4e185e983b6165c15b830b1c5916364d0867512f50a8e36f8273054617c20b3c2d50bb617642ee865f07ea2c8c1e18167191a29cc55d8aef181e25720b3c2d50bb60f0c5918bb30bb2059c2c685e90e4a245c48288ef11fa076c73488db9bb22452392c67511d223e22f4c5dd0bd20f0c47045e98bba19d41e188da8b1b2c8c1e1852791ce19d447143c38a4e17a20b3c2d50cbe19bc1a985db16462ecc7008d8f0bb217741fa816707861634392853f03b6303c75089268e4b3a4453b807b132d163633a89af0a7e303c52043c3878625644a3892912b624fc29f8393056e215431583090dde1ba43b287710dea37e470685be878719d465a847d1cb9059e70085db0bb21774330865f1d0e3a7464a899913620f0c03d8393047610a42c687250286059a743ce9d124537d611d8d529aeb39dc6d5449389261d9a6b1c633116d0b5616a84f11561)) (q (ReplayFast.packedGroup 6 0x36dc70781db02860fdc786cf0d0e960ebc2684f0d8dda0b6277ccecd18a63b647838cab1e16094c30e8c530a7e19dc7088a5f13a2383c15b8ef89e17314c64a4e3f86b618ec71f4f0994d20c244f64f0784a6314c7428eeb82a20d2419e861d08ee0e1c3338db69db3042c1294b1d83c607c40134a8d8c7e08142a683cf0b1d24260b68c3a815b176c0568435106b14041fa84cc90570f4c1f4475d8c820c5463446478bb610fa212c47f04c9094e129814f1482094c138c14f18a605c2129c75d084a20d4212864710561d74129827118a60d246558675192a14fc53081db08da212476c889a909327245448627163920d633a89368c8f20ac3ae825304e2109415f861f18a60d2465586751c2229846e78eeb08da0e4c32389529057109462988488ebb094c31c866b084a314c5758ac512ae0d6c53889f10eba26b40ed89091dc21bbc2ca87651cd23bc4559475d884a314c575853f158a094c1388adf12ae0d2430f8e111b9e0fdc1c988350286353c3a5874d0eba20aa41ac2bf16562bac1a0823b0b861dbc39b8a8c884b19cc2128cf704a5148e03483ee884b314c7388c5304a609c441a84251d0a19dc236835b131229f44e881db056e14fc45185231bae28d43af867b0c5629ec2cf83d30545148e23685951e0e148c7788a4507ee1a0c7344f079e062914782c3931cd22ddc3694f038b2a3bc62ed85ea884b19cc2124e718cee24fa295c51b0cd1109615f861f04e2314c1a48cab0cee3a14708846d148a2c841fb83930a4614ac21284cc9cb33844556424585120912717c30d01fa2252648c2b7061619ec6f085590f1e0b4c2ad864c94df0adc1858e2e93cb313c3a5425398a629bc1298cab1092325429f8ecd1512324433a89e5126e295c4e481db08d62c72648cad508d62fb64f88eef1211094e5378c53029e20d465586730cee325429f8a5f1cb211ac1298a691d9a274415b8c4f17da1d2c1fa83f71922383c0a18e7084a711ac1a4815104a63a6452289d107260adc769c62d1bc139c670886090bb613fc1a48c390032009421a85eb0b6e0efa475c2b30be120d6629883484a73844304815109e63b4c1a48cd318760d0461c81cd00320754475825294df314c1a4861f057e39c47788e11109229bc33a80fd11a529be5378a571cb23baa780c4bd11813bfe39a848e9de339c415f861f18a60d2441a86730cee38445348a5f14fa291472c8b209c23176c7084e71857e0d2430f8c5302a213cc7388c3b068230e460c81cd003a3bfc2348ef1195619942ed83c31b9e14646cd822d056608cc2ca85b7104219144244ef19dfe11a4629834902a20afc61d8c19187200741a081cd1ce213cc30f86650bb60f0c28c8d9b045a0acc11985950b6e20846558ef110693bfe0a88e71057e187c1a48db70cce216a6bac6ef0eca35d46d54efd9b96124277dc71d0dd13be61fb8bec9def1cec3694ef59bb236aa779c1db14e70adc29f846b0c5a18043c086f30eca0b4c5398dd69ab72ddc6d544259ab610925f6c62d08de2fb2341c6830ebd3bc633b864514493ac605287570a0938fe1628e3f0fb5334e1a480211d6124560ed82b708de18b466989149ddf18b4776c2b719a53bae5308b211479313e15b862d0ec52fb66278bec9dd314f43c14ee789fa348a772c5db19c1170629f85c09b6f36dc61c4ee382120e7c7564ee1922a37646eb4edf83b637aa2dcc5b90cad3b4e28c840309cd3b0622c851c93d70094243495389222ddc6fc492193d6254c18481db1241274e0ed8a429317165472449419282274c476898a9beb0c746034b2187ee0e4c3698b210e72050c3b88df506813ae62dc87769c7b30e41a080211c793a7e62b875e9d3b0e241ef4e3d804a121c6dc4645872633d20a7c3490b52053c15f8e9d1d7237740bb86449b9f383c6b7c6751479246615b846d1b9d23a6314846b1bc119162ec86450b563b02427c459082920be0f9856e900f11fc30b471d98ae133a35bc35b0e8d053e0a784f306923772340c459082519161a0833d053a1a020a7c14f19290ebe2808668873b17646b7414f829e3a14339867514c1053e74e8dcd073a3b340a786771d720d2441a8e0f1956204c4e8846d0b560ebc1fb82b702862fdc3a687210c8a0e4471e8b208c8b17644748edf0c5629ea0a7cecd13e20adc4278eb906923a942ec85ab075e050c0a78ed30e961bb416981d9105e15b42a48df0875f16ac2ec8ec112320b2c1668df0873b1adc32586451b9a19cc6558ecd1d3a3b842368675069227244038937147a17642d582b707ee3b7c1c883af073a1c7475981e50a7615b235bcdcd19563b3474e8ee108da19d4339834913923a7c51e85d90b560adc3138edf07221ada770c6750ce63ae45254edf923215ac0a1853b1dbb313c5fb4edb87a60fc276cc1271d453b5e2ec8dba9dab17642b94dcd9b9a19dc3398a349b9b373454c471d8cf61d8c374871d0ede0b4c21482690b85373633a8a2c8d6f373436940138d6e004a769cab316562b7c5fb8aea9da311b45fb46818d02096c767c019004a0eea766c35b1c253b067608c3b0ad93b2e2d68ec983ea15ca138c51704e13b1e18789c29d8b1304454496b93020c344b54ec3986a12c2178c2b70c4e0bc2760c6130a9230e2595cadf08da2b12546c49115891f264c787c9131921d643a88ac90e3) (ReplayFast.packedGroup 6 0xf0c16282bf0c120ad4056853f0a2219d470887e50ffa20042368827124a27040ed8f04900324d44e38a3b03b63a5a3fec97f12be25e423686271bc51f960a786150d6d144629f83c3057e1854056814f0cea1adc3fe43c3815a094c1e180530a221f9433a8559930e299c49e89cf03b620f415b846d0c4e0b4c37885591ded1f961e1867500a6094c3f2891f126a249423688268fcb014c129814f06921fe42368b210fa6209c3f288011381209e29f8c908fa725e43e988008ff325fc4e387f90616203e15b8ede8a2302b4407878680a7053c669834909f23a8c31d805317663afc2888538901f02b412983c30a7e19d43fe48019c22176c3018ebf1c051ff60a784f912f6292449881db0f3e291c312846f14de270c75787ed835a14e21e1c67507851d262d087fc8787053c1e182530e921fb40a783490c3e094c4008b210c3e384407e88929003384451d83930ff233d43cf879a8ff320042ca85970ffa29923a4c61f1c22292452887f9146e270c3138e2f0e921e4432685950b2e293c3fece011bd214542f8835d120d1d261fb83490e921db46a9823b0bfe0d0452381431b911f3e58e82e48f3711b42358a548787053c1ad8d15078502b605688270f351eee1c98a828f37182470882c5057e183c15a8615029e13e435b879b10821f3c69287ba8f9f257455d8ae513ee29f41c987ce8f7714fc407846d0f7625444a387fd12511eee236853f03b61eec1c989db148a3acc5554841933226dc4b889ab072614fc2368de10c5a18ac4d38db513691e6e0a789a10f362102407cad108d6203a420cabf129a2b3c4f08a53158211bc76c48278c1e31523fec3931da51f3e4768dcb0da51ade287885a815b1adc05647c589f214e23ddcd5b0da51ade0a785ff8a2613e4298450d8bb6053c1a481510a1a007461c450d89f20d240a88903067a0d04622850d1b3504e638d8728815b0d24056862f0c7604e42ff8abd0d6e210455f894d159e294c76c89e08d6f18bc09c85ff06921adc3e787bb01fa23623ddc349164203f431788b48d6f18bc3e245ff8c7618bc1298a6915ca2b044aa8ad113da14fc2358eb30d6d04e63018e10815b053c27c8349015a17fc3dd8abd0ffa209c09c88419082257453e8abb13ee0e4c5ff88ec908314fc5908a45128e2aac75989da904f053c1a484f9157e25345678a530a7e3acc09c89e08ffb02b42ff87bb157a094c0a783490f8a1f3c30f8e3d02863afc3fe839313151ff627c882710b91f3e4cc8b2118b11f164d080fd117d1eee1298ae5158225545688aad0a7e11ac1c9848d0e721d942b081db0d6f26ac07e88ca8bff094c0a783490c321adc71e814318a23afc2ff87c50f761f3c236846f15091f3e3e282d10692314412986191c7a050c35b87cf124e0d2459086690a02133c3a586ed12811f3e3e7894b13be253c37447cf92421d2c37687cf129223b44ee47cf8a7e313c4ea47bb8f9e13e43fe87bb10b91ff651b8a511386291c5fb853f13c91f163e287fd08da11bc6fa899a8ffb0d2462882530c3238f40a187fd1082249e493898b891a1ccc4a7cc5712430ebc26748418692314412986191c7a050c35b8b210cd21404267874b0dda37d44a047fd98a237d44c647cf88da11bc52347c58f8a1f3c4c387ed81fa22823e7c349164235d23e2cc51144d17fe0a78ebf18a2094c35b87ed0ffa2a1c3e787c50bf617fc235892113c6253c18481db1cf51f1624687390eca262c42087c503b636aa4c5c4f910bb19a441bc51517d91ff65338a49126a076c53947ed84a637d44ca89a913462674235898b0c891f3e1c98a7e815b094c3fe8c09157a384430f86591cb202b4752814f1d7e380c42e87cf0fda20dc76cc53f1d65380e3348515016202247014ebf86ba19aa759c62d1dda23b2056c14f18122af4708861f0cb2396427c8a5314fa297c29f8ea513a218b415b8c4f1bc21d2c1c880ac9d4b053c1a484f9027139664c98e058b6e17aa604c41b04a6053c27c834915ca2b04568853f08d6396430f89ab101e04e675781390a71203e4f68eef18111ff60a7834909f23b923ddc7bb101e1f9477987fc94e7271c5398a5493bf277c4768a509aeb37d44bc4bed9ace14e255ec46d08de2afa1e1c0fd1d5d09c60b6853884a7053c27c850f0786240a0a7c253029e09c46298a4115cd250e7028bf6909312fc46142718ce609c23e3c4bf157909c6138825398a632ac5f68849059a0b2c15a861504a613f424c8109072235d46e787c7004e0e6c4a14e7b9dea0b4a5f6cbed18a632aa6e7c1db1cf636aa5f6c67304a6314c6ba8677127e212430a82b503b60b1462980ff1d7e13f45f64d7590920afc7854bed9aea0b4a424cc531956094c7758f071db2187462983490a7e2fb433a893714c238440ed8dcf07ee212423a86391d6636dc5448f0c909319d45308ecd14ae11bc4244bed84a63bac7838ed90c3a314c1a4895703b62b7c7088ab307ee2fb423a86391d6636dc7528f0d82863c325f6cadf0a7e2b54766846f17d93c4e31e8617188315346204f118bb60e9421a4c918c4e3242787c54f0402163a783c25318a6042c64a4ed98ce63b6277cc7310d953ace02986d108ea13f430e864106923a4c0ea8109093231347594ed99d9a094c77c847501fe3c1c30e8c531db20d2464a8ebf195619dc31c8e11127e)))) (q (q (ReplayFast.packedGroup 6 0x1a0a5f3c04509312f962378dd497c7152c6694bb18bbe15ca5b8c31116e12d9e038806f16cd0f5631e8f0f07aa009a5d7c5ad1ce52eb65d68baf17c615f45f34bad97ca2eb42bb8bb097cb15ec2bc8be483bb00bc13581dd03853bde06c811e9deb03640a54ef39b720962777c45909be385a776c4591c2d3bae1c183bc9dcb36e46214ee38946130a687c0dd1a1d3b6603d886e9d8b005c7624ed385760ca2765c5a10be12c26038806f16113b1e2b38e969d8b008c1de4b49804a008c1678c4c85d32d2c1748b4899cf031467340e581ca04b2618c03718613b0e01b81149d6f115c1c283de9aeb0dfc34041fd8ba635d2026c04d03f93abe70e822e9d4f10246a449c189da143c27249639d4e270418789629d4f0c3418589789d4b13bc7364ea3824e050265bc047196e07ea230c44308c13a5e02381fa9cc318cc32a4e59993e0d8271ec5011cb9163e0f9854305ca19842b643d58a9a0f542c74e2f8bb207cc53c8c030ada0e0c0228e1181e2009a1c6c61109ca13a41c686809c131164208443f89f610fa701cbf3093137f624084b69b93305c7614dc7808e273a400c517100136d62658b5a9b0727d453d83091369346e0b9815698df012463745838b06346a6bec445094633ea1bdc44b06f60f1a0eac25d04b207542e345258a4a063c3ba4d758a8a17226b4c4ef1cc135761838c069ab7015c02883f09a8b0d4c6e34d3f8b4e16423e9c54b0fa534ce1d5839c99c30ae433d467998a619e202ec44500b9334e2e885c8993f16845b5481389ee14e2129c4f304a519e64098678951b169c5464c9189f63c42634c5d91d9531562ef8d688dc70d1c37141c38172070a539c4ed14e51a8e06e8e088cfb13d46924439871634ca21bc4390cbe10da1b1c28b0d4619f41b1477b80ba1ab43bd8011000a34fa373c06f0dcd00e601c8c6698a329540a74c49855e07ac11c453589da14d2609c045187a0442607c54d07ad302601b806a97ff0d2c0f582e48ad715ac53c8df097db0d2c3324bd9808a0eea5ebc1651892322a40dc5d910352ede20184e28a6b143c29a4bb5825212dc4d184b4938f04a4180494b924a252a4b4c969138e25fa091c1230601271e18589c692d30c3c1868968971b17641da8eca96d70aac2f84095819202524b0c30d12c125ae544896a96a315cc2b68547077502b60568964967317641db8eca964f184c30582fe83af07fc0eb4b2188da12423efc34f0bb213fc3ef4ad1808a0452403c641100d2a1e1418285055209824f1c9e30bdd2a1611f826c94ff289c25e8a2894e7142c6c14269971a2cec1348bb694ab0d242864a3b8c7a2c9a4f2c92513c9014e2c8805317dd0a5614a825c93cb11f46fe416782ce104a4f1c2950b91277e14a8258864f08fc19344e1806213824eec1c704bd2756072812a939f0dfc01349c3941a130450349b7871610424d4c12d0601268e22d83d8933b0af46fe49958d0213a24c6cabd181e2b024c5c63f124a185a4c3c37d124d253e75b88a881d30c0407486168f93210418787c89297190459349498ada184c17249418ada151c2a4893d81ea009a493c2c10586009a492c2c71249200623e8800924b0b2401349219d8a22921c3c3871145242632084810592185a483c0f7004d240e093883f096611fc1ec485d8c8231a242dc12705f5210651a8a27098228b241ec4f919c120de07080e30c2d209e0d580b0900313cc27147fd81ce12da3fcc5450fa7175c6ae47bf83de15c235bc5d7069e143627c8664880311bc26943c3869224241724387912a12f444b433f8906104a0b7c45b07e105260a48c12803b053c27c8539003a14c20a4cd450802305a00ec14f1c22182428681af0c06176c1a48ebf0a2a327c00e816f182502b676386430616259200ec33d187200741a040538c7a162a00fc3cd07e1004e1e180ad029e13e4009864300a6185430782cb058a126407f8109064207ec19f8ea71716076c1c38149077a007c75f8558829302b40098053029e13e430a849901fe0cfc32183c3058a0c84165810903f63a9c5c581db070e0b340af8323073630742098bd70a722f640b6817d18ea110c5b58b3916a2052405d841f0d721cc42304387874a1efc771433f878602b400980ff037909c609584b6837b19d44394053867e02b430e814f1c2206f400986430786014c07f8271064219d44508275070e1adc5eb4275909e09d235bc3f711250e1e3fc8934867f02b400983c30c3a053c70881bd0c8613e402980ff0642096c2988515082a2f5c33a8c5912fe0fdc3e9427181fe3a9a12dc64310e1094e0a884e8837b053c1a4847702a230e401281bc803b00746cd41bd89f20e1c6be84e88067256c0ed89b480270f0c056814f09f20d2400980330c1e0b2c75f825b04e20cfa019c14f09f20d2400982710679004e30e814f1c2213e41ad8c530026185419986b70a6203fc28a84150065004e0a784f90c3a004c138814f09f20d246db86670a61004e24a801280670c844388bdd17ae2ed42de88d88027053c27c8d2506b6334c09882530c3a384424c860d08f203fc20b8c55064221c45a88bd7179e01cc1bb827100960d240af8323187630e45b58b8b037a052406c803300251f9629e8eb28ab320dc298451186fa0f6a1e1c10b015b02b40a783c30c2a0afc16285110cea294435b85588a23) (q (ReplayFast.packedGroup 6 0x7b40134c798c8231e46b64ffd88ea36127fdc347069e3fda7fcc0b701013b4e1aa8ed29fef198c7364f4b8a1633b2736c47d0a2e39b431c8f4a92c718cc3298d0f096d0a464b18999148a0c244ed428f85220a3c5ca4ff5861e22727ccc60f0c1218547cc4fe381ce04c27e8c15509d13f1e0798103004d1a560c486949f6f152c7f14f63805a32124ecc5d913b139960628e64814b01c4052458f8b36163a009c557002538ee2258e3a9e1301447e84cfb888a33ea763c5e31f6d30c609a8c309a4f176c69341a78a96069a0e5c1cb1d8d23ae2db88ea8f4313bc3d04ef782fa3f1a686c5d31a1914ae31c852a9d8317446a04b0980da2c2221cc641087100e6028803881d30b240744e8f8bba2a1a2d1c6310b450f0e15f83c29d072f14747499d8c3e26724f1c5d113c5229645288ac85e30c2c1784c67858e3a0a4b4c9691e1226aa382c4df1d811b560218c668d2b02dc7b145e7852e36ca229c10f02260114479429383223bda0dfc1bf0d2a1b54382857d0526114c2f34ff3821203dc6204dc38a7a165c25e8dc2826f04dc3294ff18bba3c927f7c5190cd1370e6e18c3e9fdb019404380d49fd70fcc66d83f08287050c274456b8b6215aa7f4c39b09313f9e162835b05fa0bfc5ae8e2296bf18ec74c82c506b62d7a597c5b1165d3f962f1882c9f4718746c34c5998a631626e1cdc30e7119c617b81a30675173e2af8dd91f5103b6058851901da197c7d140ed89ce138c076860d0c222ecc3388d910b9d3f8e6a085cf0bae0212453c63b1351229645284bd114d3f8627d8498985f150c6174fb1896e03741384fa985720b5a17bc29f041104de23a8499008a0ef4011838306fa12dc09b812b05ee1b427a0c5d31f511e0e15d87828efb145c3be4dbd83b61d843758d9f9e82157a18cc3191b792e267d8858a969712ec6cf42ef97022e241778b4a8ef711143bd4fdf831606927eecda90aaa311c00c810e8c0314f43148600976318dc68f43a7874e2ec2716c5971c59261e02b89869fb70e241eb4fd9803200840884fd7853e0d827eac0a903651f2e01080251d9e1f2c1df4fd38196025a7e8c0cf1b3532162928c851ca53f3e0dc8fcd81520d824a9c39312a52f0e0718bc29f9717747014fc981be055a7e3c0cb1f8b00f4049496b92d62a244d64fc3946a275c18489929c8317547204fc18812342a7dfc5d704a20d1c1414ec98bb62fea6b8c5dd03da35c22b5c56b14f21e646f88ec88abb0e4c2ae4fbd87a634fe1028d3e9e6f0d2c0f58b709e0306c429b4da98046006c08748bd9e6e22f2406c80d11a622fc25d88c8901b203478088b8901b130440644199b521062718c61b1c613bae2e8809d1dd6171a7ddcd1f1e5e02c27dcc2b903b60b5a717c5ad1c5d3ede2788bed8c3e2fb27dac6110739312618d8c488d6b036435a4fb3897a367a744c0df1d1134b61a4861d1a593ec6309860b05f93ebe2f081ef1b753eb6223819b0d353eae02889069a37037c68d40c381863eaa68cc0c51a311c6629485088d9f12fc2608a468bcb1c642f2468d8d9e1a327d5c28d0d3d3ea62a285709f4f16142c386169c47388c0e683429f4b00247294fa38cd23e8630585c69f3f1cc47c34c05831e30127cec22b042616427cdc68f0e620f227cccdb904c13e5e32f85f29f2b0a342f34f938d5e1c5c1e54f91818231ba791c4db1b523c8a7c7c0d31a1130162238c049f1b01c4147869e9b2b31346ca4f8b80563e260608cba9f0f031c232475988b23c8a397c7590e5d35666ac8c889f0b0d6c3354921924222b27c1c2e5008604427acc5dd055e3d627c0ca4102e13dfe53584c1149939c67388956838b071411c4f7d926224dc260893e9adb24946b64877916a21dc18788929ccb11147324f7b808e0f023bcc0b50ef13de601e81169eef011408b4461883a11823c6c0c10f1a11927baca2f1ee719d454d4f7180220f1a26bc0eb02a910b621684d71dd929be3138a6e9edf13e43f64f6d840a08da7b5c07b02d53da623584bd091d3d9e1d58d229ecb33145424f6382c206927b0c6370a9616223e5c5df0f953d7e33082af19653d76425843a859f009401182ce8dc709441a386e31eb70a0c06680929eb30d2c0f5827e99a3145c6684f578a623d5632f85ea9ea719cc52b4f518ce627227a7c3931bf13d3620285c69e9734dc25a4f4987ca17ca4e2c30b061e27127a3c15f19c93d1656a8f438cee297a7a0c5fd05a532c6658837a9e7f16dc6a1c2af0815196e32d8d2498e731cc2ae47098e1e1c22672c0bb06f6107c6a1496581823392056c0ad12ca27841848a529e7b19d453f4f3b8c36187464e4f399102076c46a4f378982233a574c67715d13cd633b89d09e670aac10182369e63196c797c1b10a713cb615c8f2b847e0caa794c5d70a961722793c0df0db13c9630e834f1a593c8e1c584db08313c8641b80269e3f187418080e90da204b278ec3af0d05338e00c8ce29e37169c11a4099807a026278acf15183e234a78cc5dd1e2f16842f54f158cea226a788c0cf036917a627d85e89297252c01345998b323c3e2ec85ea9e1b08c411980690641069e31b858a817f14a40d340a5809202fc14480a49e0f11d43208127096d380e30e84ef0cc9025627e8e02806b00d404a4d0f88ea12640228d0e9e0b11d441f468388da14fc1c9855d07ee) (ReplayFast.packedGroup 6 0x33a66748a24864b0c946e640ed80a202bc05580ec9ab719bc334860d0c1618ec2728d9119a50c964b1832499d33ecc5144cdf8a1e390c7af866f0c1a18ec6698d911381333629e82bb0c56337c7694c6380a2176c5dc432598a60c9241ac6f30c010cae41a86fd0655316e3078613058219ac6218cd28c93076c63187390e7a1d9437982d705b217f43244325864a3732509c29d0cd5170e33a867314590c962e1832481231c74509809097a33b24545c4f70bb633b429c81490196333438e8a138036305a2e1c0510bb617bc2e1866f0cd218ec68b4a1180a2176c676851517710a0e2f1808f0505283e0288d1f1771282e14e81d51f2a3b92192cc53064928260668186932f342c6ad8cd2864b0c945128675150520d615d86270ec51e062a58ec10972265a192c325152a1b4e33a8a2a864b1b4c7ba8835140e11b41928e010a021e0451983f70d0613342ca874d0bd61dc42ee8dd312591e06700850108da33a41fb86750d0613342ca874d0bd61dc42ee8dd312890c962368393064a28d45198a3117a221043cf8a7e864b014419285950cea19dc54c8f570be2170e28a88dc864b11b41c98ce907ee14fc3418df90a021d7c3b2866918ae1dac3108ed10b860c943c04835906a281e5458675144d20d641a81a78b42069a41acf75072620d451a8a311b8628a4339879f145920d62e88e571069270e2e885ea906b11b41c98675153a38cc3b3873b09211b4e5078a07141628541c9846d0da6284c1fb8835142238044e1850118b520d61c98dc30b2e282431c8f1c8da7281c23689c30da61ccc62b8673141a1e7c5048dc31422380441a8ec093d700844f549c3940e270c25e879f1411069e7b081a709723eda7cac60d136e19a27c9c6290a7a337a753c31b18310cde7e083371d4d01561a480548f772a2c3dd8a9a9ebf182c721496389da258a16ac35b05a93c8666586169d6b13bc1c68ccb80a2332a748c4ef12c5396e07887ce9c8b06c429a4e438a1e19a23e7c0510f9d38861c98a269c3706e45884d5b8aa23822605c5d10bdd2d3628b84b49657176c6054961873e3f8249ec051020e24f2442c8ad061a2212177c96113250bae06e812c85d30bbc17582e916990dd61ba8396907f176c5de481d80f609ca3fbc4ed1af11f2e22283c680a31f2c72487cb00a2356c40e47cb8b6e01442da881c80a319d402840578bba2fb2028c7f700a216dc02b4587868a3b222c2c7690de63ee210cc61706723bca100c29d1f310746319831f1d21073e1f1803b1e760df410c820d00a220fc100851107b202bc10481cf03a23ad43e5420184020f8c01d8219041a01442c3858508b619a22c2c37d1c36161c79d83d708ea03cc635802684030f8c01d8f3b06fa01ac0558c2907b216141008b2a9c370efc1dd85df1c8920fe1f1803b1c4201ac01d83e303fe0df41028e1b0a2212044d1883e9c430df41f1803b1e760144055892507b20f5c1038585100d2c360368073161926de26d8459136d323e7c9811e8e5f358c39784491f290206221841f08be323c040494b8bba17ca403c8071295372e2378a489adb185c2428483004d358e224846499d739ac7bb8570886710cc6a3406380c633660d880d4995f396c3374c238bae154c12785c89823021463882fc97c312841494bdf866a135a5eec5510aa63f1a5e8c59719e92ef630e8cd8971735ec3d042eb85da0baa2decbe1177a16f45ef4b579c863042595c051006e3c8258ac47d096903b620680ec95bf112458a487f9fea21fa544c29906c20af431d830092c7143c298491398460a4a34fc07105121a7a45cc94f115906fe5ee8b8b17a206fc5d147779c7632bc1bd443b8be610ec066871c8abb0e4c249855c8e3b10ec71084348cf30d3c33082af19662402284ceed0a6111363518538887b018c117436586be37a218ccd8510a611ec087419f8bd2184462a4165869e2d5c6b68777033e244c5ab8d6d069e3fec0cf8777200a403c1a583470cc619742268a1d15be05142848a8911a6190418c8ac51656059437e87010e6e1afc3a7849102d2353c1c8842100ea0fd421e8ab282cb0514644835306ca19b40b285010e3a1aea284cadf06db051464586e90de21be435f8c8906da0592226c6770eed0c6618a86792011067e3bb86771ff62d5c1a783470696403c3bb900504c6067c75c8a92833f19743318319033e3ae4506419f833e3ae447f419f833e371445c419f828a126c2368d6317ae322c0cf86e90de2315c35f873b1a9e133c0b48491089a10840188ff90a121d4c348477799d635b47af8a348ca7372c63143198eee405418c863308ea348c4b186531692404a80bc1451da5405623a8d2312c6194c6d4901387c2268a471c97f11c605144b946538c6611d43295005a00a3ae45ab834b131e19dc4bb500f8cc23c5a687c5a10bd9194e3298d0f0969402623a84991e0e40247824d6d8ce6403a33cc6791ad940460348ea2a01f2d5c33a8f5f1459403633a8a6ca01719d4500500986fa268a803c4751e0e3f1c1be8498a00b2d5c1a58c949adb348c081839b1ada3f1c49281d110b9400e49280270aa61b4247ac8f7098223d2800c2af13b13ffe011801b022d35b648486d1021e35b44924e439346390a6b6c37d1e0d2d5e2898b5680af015c1f887f698f3249463c4ccf808e15a466741e183c2))) (q (q (ReplayFast.packedGroup 6 0x7d40f2802695a330d41f44a3181c62b422b7c56f0ae61844518500d8a8e15241a1487990f20c3c44a4e7f869a1432554c4c1097a2aa2367c6cf14ae12f45254bb58c822ed26cece7f0501360630d85950f32359c6ce45e9876236042f45007804e1e641d08d9ca00b15246f850038a8e2d5a7fdc0ab037130062ca8c010c76347c7fac8dd0be13fce0338fea9fdb18ec74981cd01c93f6e6238836812f23ac04b486d90c622c403d886c9fa337bc01a83f29eaf0a8c4298cdb08b63d5a7e3c20d07dd30066008a409f8716544e14fbd91ba17ca600c597180219cc8064fbb988e24227dcc8dd04653bee58a88f29177233426088ba9d5b0e6c4834b7796ee1582753cd6908b2388a712c1d50b95388e23b84ef1b373f4406f84e89a830bac1804d3f8c3a11dc30b4ccd875a00dc1f94ac3872230fa413c827016213547f647c78f8e2b0a273c35f0161121601e82848907120c242841302aa139a17fc2c505fd2a7e5f38a9e994b16540588ca50be10d0e0868342873f13ec6668499073e37c2666c4791be1318616287db05ff0bfc7114c0f8b22162c22d8c0e8817176c20580cd029130066008643054130067de8c0092970abc4a5473d89f21cf429c4c5f87a21642600c2050c7e16547008de906be162c2c8854d08b60f5c5f6c8eb01612f065d883651e5d0186030823497133bec645434381f2009a072c2c506b60c14072812d068600847124b15873637c257fc63f05322e22091c2c902452a5630e804319ad018651a8a8d040a18fc0308067124a0bf4180835f1a1128d61e88d3e81d303a44d4431383fe078c11a41e786960af418981e705c928c632f8498945711fc6cd4a1581be0442505c46d1dfa322a4c9c50b1629250e2ed8c00920313dc5f645938b263502177c2bb047e0bba456c5d1141619aa300ce011d5a37a2299cc530541050e1fa814289a708fc57f4329828a0c96237894285df0fdc237814518be134a150c2a105de2a6c4568a35064a28ac4c98dcd09ea19f47488a91152a133c237863b0c6e2f02150cdcd064a0bbc4568a9b09ea19f43f68a910a66240454a8a2b142a264c15c846f028a28d46308a9d199a18044eb87030c760ca46ab8d1f1b2a0d4c11d88dd04060a82515c2ef064a041445642ef8cea0bbc4488a2b1b9928be22d8fda945728bc192861d09ea19f474889ef145228ac496846f020a25dc0ed84cf0c7618dc4df8a310a7a29ba267cebf1b290bbe1928fb90cea28bc4488dcd12ee27e415c867d0fda28a447885330c4a28ac0a2846f18c228c429e86011d4e1d8c38182ef0e960ca431d8d45099d31860a28e011bd214041a98c609d4f0ae47534c638a2a318a7dcc3250cea04144484fb799be143c5c549439286374a7d9cebf0ab1282e50589969df7051477d4f738baa2ef2797cf2f01613c4e23a8d9a8a6713d423b89c10a1e14ca442c8851121354e11f8d529d5b3a841b04bd5815206e2177c2ef1f852f3605581b28a37146c0584bcb85723b7a599cbcd1796107c20e8b3297972f2c2118b34979b2cdc5ea842117992d265a483bc9d4f18043798c8a85df0bbc4df830b12ed0bbe18782ee932328bc187899085070d3c1414e5f846a08c4068806a8fdb13f43f6432598a60c922acc4f90ab1281e0668096864b281c62983249adb0cb44cb4325864a3732028c0511ad9201e028880697bb01445ee4e2f80a2401a708c05120051b5602886d48bcf01442f341e180a207826f8c0511f8d31e60288c789b8f01447f948dd80a223726d9c0511c5d2f0e0288bc2988301446204d9b80a23c4a6cac0511f75359e0288d949a9b01446e3498b80a2262a3ccc0510f312ca60288b28812b014404a43d580a20f52674c0511c2115ae028856a904f0144413494180a225024e7c051139d279602889e4920f0144483474980a21d22493c051124d24960288924963b014458e4cb980a23ab25f9c0511cbd2a7e0288cb8950701446f84a7f80a236ca4a2c0511b35109e028842689ab014426a484d80a2353239ec0511acd079e02881e683d301440f441f980a207e2058c0510161009e0288026899b01445f9449184a23fd2192cc53064a12445178a35099a161c4bb879f145229fc7b4873d0de621344df863b1766347c2878a2b18c6192449645878c3e161a266ca25072622447d98a2919d2370c3998a3118ae18dc7008e430a0228ac5f28781146512461928f731f6e3ee454186751202264c7d98a9108d62a7c2ed8ea70a02143c28a8a9518c62514266839109221ce43b28e571c6d133627b8d2716560fd403a84cd0ea21b0429c819d02d53a9e7008bb317832a745e089d6953f0c943dd846b09221cf437988551d9a275a541cfb91f6e3dcc192861f068a3ecc764867512021eec548846b09220d1430f8ec915061ce43908ea70cbe13b454a8f75128a01ec21483f7153e0c6c4e18c191ff3087c2f74ff5932e19a2753c765068a187c6bc8a9f1b5607647534fb99ede3eda009c4f90692387c6bc80129a2b0d6c68a4fb78cea22b27d9c0510c7214ac2898ebf1e0202c217fc0e505fd3dd615f831b17fd2fb62f18bec8ab301442ac433f8a1e270419f84e6864b314c1924c6598ca23b25dcc73b1ed103b602885db01da2ee4204c5db08123f0472081d50c16284a7b0c0971e3b03342f7459397de164a719c2bb1bc1) (ReplayFast.packedGroup 6 0x23de0268937145a295c5638cff09fa13bc51e88f714c201ec1fb85ab1a6614ac7e88bbf1681225644a84c111352cb633a8fab11210e1e321879f070d2b1e52b8f671459220e33a88828bf30b4c2fc864c94bb042407b87988563177405482b11f3209fa512c5ad1de1161e33a89ca859b07cc40d85470bb216b453c8c030b0e0b345ec49f99fb604424dfca3707ee292212dc25b0f3e377a4bbcfab0a652506737884b1a71239631c861f057e317a44fc67d1bbd0de63078379079a249a442cfab144d15be3218cf28ad70abc2ee8d6487eb19d452e425b84b60e9e33a88a084b719d412d42978b6207cc1d34209852e0822166c2cd0ad5096e12d89bf04b6190c442825b14520134755864d0f221cd412d856f07ea289c61f83910a661e3e0f98e9487eb3aac326878f0c860c847f9894084b7220c755856f11ca0c1c12d8d090b6e22546ef889f112e11ac7d5854110ce0fd481a81f313f230641c88e3311110fd62a0846b1b860e4c1c888930b0e349c44483f509a52396026864311ca34242d3897691cb225c0268eab0c9a1e3c2b78941112a1e4439a8c3f072216dc47289f98bb2300a4a0c895113e21cc2358ac6927b041c4a0492d8c3e39fa472c895113a239477888928adf19d445090130ade096c6ef8c9f11e32a04299456f8cea01346a588f10b5a15bc4df48f19a96013480986750c863f8c2ec85ad14f224f41d88bdb021640fc6f78dcd1f460d1412f892d144a23c44fc807b047e2cb25edc04d1a96190c2d6897786422f6a49ec93d0cea19347f185ad0bb2300c4bb4e958b5a3b524bbc7910dd616b476a81d91d2a25da7f1c5b10add352e02690130a66377c6a58c9f821616dc64f4d4b8c860c842db8bda8eb336146a587591cb93abe15785b71be515be1d583f30ade08845ed4d6584fe0a140d18eae98ab403462a486390c6359444e42c38b620b0a72dc2bf1cb5358e2a1900295ff0a5c57f431386220c4a063c0c71ac51c662238718871711641c54cfd818a33f205fc0c5017d1dee05e877a8cdb183c3364e598b563962518c49514613eae2db894a9f0700ac7294b0d80de2c32100c333040118ce17c8fe28873008c21c41378c6604da791c2bd1f05360e01d8faa95bf0a3456f4d19831e346238cc18f0e310e2e1c58f228dc7175c3714cfd888a33f205fc18f017d1cf639e8d82a0273424321832104b601347f9c5a117b53fa60228d009e3317747d14d099e323422753ce2308260464753466d8c2a19b44e04f2b989a399e02283c09b972ffc086861512c2249a684cdcb057a0c4431f820506021684700901b0b22399c22d8c0f11d634226e5cf2b06360a2415f8e5b01fa153400d8023004a372a541ca831b093cae8208dde852b0a541184dcb868a0afc60c8c3b0c3e18dc028815699d3372c5234a8387360d0a424c8491199261e15d8f2a803f0c6c03488530546007c4c38ce900421f3a417c06910a6007c1e042c383e60b0c18d82e501e2404a161c61305820b0c541882e9f63008c2094e5b86360d1472d4f9d827614e24d2c4c1097a2692597c3ab165d3a3606e81409cf7190c33a83869cb30eac76a4e579fd237c26f9cf0d1bab068c13f4db7869e022c6b843cf87e20fcc1e783c0809b36b40264da5855e17741a58f59034607ac6f94249849202c264fc67d1cba36347ab8ff298bf3f246db41c5838a08da461c597118529be03d81451b4901362ca8f0f009927362a0896f87ee134a026c04d1cae25bc3cf85951eae27344f3c6751139273602685970cea227a4b7c04d12dd1f1e74687c692df19d43398a410b2e29b249ec62313cd22f62368dd4917722f42cb88ba859b0b341a280df18711cf639e830b061a261239ec9cd061e25ba31ec63d07a61bd623a8fb085e70bcc0f1893c809b013437a8e570b2a327c39e83d10be21cbe7ce83f08deb0134600814f05110e5623f827086f31854161827085e734a4083892685e319d4367404d809a395c60085950bd6198417882f311d6165431b8ebf016217c41088c5e85e7300414442f191d618dc14482bf1d7e30640588c3b1fde3f22144ce591bd109ce063872e81b70afc1a280db183108f614c85f081b7355419d404d8b3241140268c012085013678185751802190c824862706160adc6f48353208219d43398a41195628f449b81db13a614fc03d8a6f1cf632d43748379072a1b7437a882304e60bc4179823d0512036c0265049980241047a8c6751ea1411e02181faa08b30048208ca0a08739f4820cde90e923962568c3a5192235fc56844d38576134a81fc34b0bba3d640f582af03460a141198231063638724f3c6250c4e279a72bce570a6517a62ef85e8824b04948014d9d9b3a09fa6d6c5dd0b2a36b281ec0cb050140ee2f18bbc8cdb143c5ef866c9e27187478950399c3a08ca81bc47512c237c281ac30d113940ce33a8982a06319cc5354bc59c8605725dccc8b17721bc24b6cbc512da0c344c1502f9882162a816c3a3120d40ae80d863b09ea36527f9c5151fe606ca814c34f1c6137ce6f98232a04f189431190258cea296a811c6750ce624da810cd1d0cd130066008e578bb2395a80fc83702213cbe79785150a612a9655280b0a03b12045da501b86be384a69cc5171a7140662668498a02b0eac4294b2f8bc22cba809c6610ad507d60f98b7083cb)) (q (ReplayFast.packedGroup 6 0x37be27784771a7e39446cd4dc98c76332c30b8f1f03fe13325a0cb41086936de1888d2b012136562778e6c9ae718e466888ad915a19a26b2c5b71de1352e2e8852b177d2fee2ea8bfa9a831744699cbd3183134ae2e88e39138516262a8863707122dbc10785889a4f16dc2f8822d07e214c422d88dc992313d46484ca39f9230e221fc5db074a10fa607c4f51b0a2f9c65141a1834221921e7c3cf181d2cde2d68b50965b212c5968b3699d31d646594c9f80ce32460d9853898fb043480c4c77984e14e22cdc1f30b3639ca4acca1f047e256262fcc5f142d30761c48c1d1d39071603382b30389317e52289db128e393c55d4c498b4216dc0f580fd0ad5220e567888314312cb62a88b2c98833d6c13f4c0f8b6e20bc7ab43cf8b4201a41e74bfd8b42270a104c239041208d25e9cff90bd52a0e2668a82969b16dc15785dd1bfd068646981a111452cee0488328966f0f6442580af1c492cb62e885c68653236443288c91196223c46a88b5065221ba1cac023079a0e521e8c0b107a20fc2112c3e9044a0faa57ec39b079a0fba563c389096d2ade011901c9547332425a4a5b8f32185a525cc3504e2008c6e44a2b8a9628ec5158026813b212c04e4a3380460efa516c84f0cd126567c88c6f016a2cda4c9c9930af215ec5e94993973a15dc5d4498b999617224b7c045203d250e05b8c768d1b008c00d811083bf1a340ef48f78c3e0afc02848f5857a18fc6a048e5817a06a2441c23f129907de6b981f71fd11676318831d0b39203e32081271325200646e89d88eb320cc29c46cf8a2634aa311c799124a1b42274c6231499096e1d284e90dee096c5fe8b2c8cb713dc31d901b1b29188e25e8a588b3318ec721456f97620d9472280b089d30e943ac4149829233b21c3c477070e0dfc27444c184ca31044c5432b8bba0caa23ec6230c4a296a030c2050b4e0182195c2af040a168481c8284856318ec1028e010b42303a04dca3d0726292a049c2b101263a3a048ca810122026c3cf888281233d4433a80910136190c655879f0d9e28ca161c47d0c722d3209fc5dd065d024633a813f013636cc048413f858604fc2cc865b0982026c161813f0122041430f8801206215bc7fb832a8adf176c2b7432b8c8614fc3398e7d19e624dc5008a61057608fc195456f8ade19cc73e8a41126e280429f82bb047e19942788a61065711b40a2832a9003024432d84c101360b0c09f85db068a187c33284f1068a396c23f88e48cb702444a1813e89830b0c09f84c1013604fc048865b060e2ffc391caa31eb1196e0828627009a190c3398cf31d8e29842368ac70c9a3bfc3c8459989ee3492260c5e302ca196c5fd448b88ea3f82048c13f144a122c09f85db0586026c02684c1101e13dc4098f4b19da06c404881488983122c09f809b009a2694407448b935e04fa215c165107d04fe161879f027d059e30d850c827f19d4026809b058628b426081670c86200447a8f7d108219cc5258a3d00f604fc2158db31efd10ae7a783930ece1c8c21483f7189104fe3258a3d00f6260440786e50b3216ac37786e90de229b47e887210d7e150455b8b3b1ed605a4245813f031210ac3c58afc9003026c08282c309820134339849b11ee203a0b3c675013603f4260814f009a026c51682c301fe19cc5008a3d1496190c7be8627101e14ac0b38599100229b4530854108da25ba260c675098228b404d89950c862b1e563884089ab13542f744c18cea28b432584c10ce6400453544c189820b0c0b2804d0c8632542ee82b71bd607641578f1704fe0a140d18d3b0466300e2db8dcc8983026c07e8675145a026c16180ff02ca190c4208c950bba0cbc60182b70bba190c42084c1058605940268f7f1bd6076475744c18c8625ac26080ac945b19d45164c038bc207bc62f82af0b5a37ca516c09b180636cc3218673192a25ac5164c5f83de267a624ccd114c1300e601809b009a190c3398a41147a14fc082855d19e5300e0268977101f190c3398a41192a24dc4b5880e858719d41614bdb902631f45954b2d89ee204c2988c7d0276143c59684369547183c100866a95432a8c25f8aa0934b06b4409499f8bb216b46db8b50933726944cd84bf133d093607f8347049a37c25dfc8dd0bdd19b6336861685872a041614b419d6e0faa596cc3507d51e6e3cd8ce885870b0c04d88838a661b3e82086458b6e3d5a2e1c61310350b0e2e1888301361b3c161809b009a190c339864b1482295c2db810519e611ac3228ef114792b1e03485b718911e4e05585b71fd51b3e4418627009a190c3398a57132a1b3c3c98cf2932b041404d48838b86190c441830b1929220e04d804d1106227c31386cf0c9a1e443218995192928b602686270c9a1e444cac6eb0dc9227e2d59014913335fc37b8c910c1a11e460b866891073eac441424d85960934448cfc90681220e02686430ce6290464a880f126d21862db885283cb07946dd47938c9a1e4439a8f68870f11dc4ca8d688137026c1d3425b89ea35fc37b83a508f2397429c8793182e10da04dc8830cea026c12d83871129026e33a809b04b6227c44b84bf112228b444d409b8cea227404d864b04b5026e4488ddf165a219c30e804d101e21cc08588611b1a397428a850f1faa2f4442684151132224c1fb807b013528b61d58fb51b09) (ReplayFast.packedGroup 6 0x120c166c2f70ece33cc39d8c3f1e8907de4ac8aee83d71e4c70d40938026301c0158e8701260b3419f40938026301c049863b059a0af430f81eb1fb21a3460a86170aaa07d43308e8a83d700ac16680931e6e18ec00982bd0c3e03e408688a703fe30741a184cd1c1631341c785470651024e17182cd0026024c603802b101a0b84009802b03ee0bf41774093859a004c603810d002600ac16e832903d60d2c5ff82c101250b8e1718013180d0b8e015847f05c60b34009832903d60d2c680803d1ae111fe17185b0863b15740338c9085c7004c0f982dd0b5a176474a89491826198c67441f7869607da16ec1f3201a206a166c2cd057a004c16f82dd05c62d342b542e398b60b3671982cd00260b943318e42859b004c5ff861f059a3f6472242cd9c6603e40868ccb00262ffc172866119a639fc2e34233882a270a02bc47f158d004e009831b0b95004e3cf8233069a0b8c02b8013046612d420a89c3029d004e25a82330c3e13e44f782cd0c3e08cc27c84b502160c6c18e802b11aa004c69388a4859b12d4119810b05c6105473982cc896b08cc171834d096a015e1578056896b08cc085831106360c7401584b5101a14d427986e305c305c417088868dc70d346ee4535863a08cc085831b096a203401583110a6a34ac371453584660b8c20a85d9127912d611987390a6a143c0b684b50cd11ce61888233069a13e4085841506360c7401589c31bba1b8c45285310a2a08b47f546e38f1e1b8c646848f0e721ccc3b886f918be20cc4de89f3125227b46e989f690672354170c88f05760b82371c9e115822afc5668ac914321b8c55e82bb1f251e3e49f89d114f62914502879b14d229f431589cc8dc72784567894d1c9e28622e5c31d00563a1a241ce0f072633ca17bc5611b5614f457842e1910e22d446b88c9117e18ac29e846b1bc508ce11984150622369216dc2f70cd508ce20a831b15020b8416d848304663f643468e67138630e450a803707e614ca119c23300560c7418d8e911d0d08ce24182db05c2105418d82331fb2270c65142338636105417182e105b6120c1888891034608cc015831d1b1a3a1a119c891179a3a2419e84271e1208ca2d8c4f50a7216c40678c908b631574299448380560c745408311082a0c6c2d884831d0d16c64e18b3a8907337c19fc5350a1e13b45e68483067e138c7d881548b37182c669455d8f263242177c93f11fa27445228a5f140a29a41778a7c830b2ba453d405780ae17740c28284896b18344e044158b5a10f217ec67711a50a5e638866a83bf17242e58551082107760138bc301ba12d2015c02b1e6e02440ebc5d71a250756371803d1f7d07062eb85c8813f0d84335402b813e00ac2cd8d088057027c3c7809f03e6075418886431802077c17e8c19057a18ec608802b01e20e84022879903ae009a015c3a103e60c4402282bd0c76315414b8d290c3e25bc08885651cbe10540f98c55052e106c2ab88a517262f1c0e0802b042638745e481dd168900ae0f98b930aae0b4411c8b05106600ac5bf42fd813e0bf43c744158c222ed217ec1d5057a027c0fa861f0c763134022866105fa0eec180c5b10bd50bf630f804501f2125452d41df85fa027a015cf830056077a17ec1f3175d075604f81f302b72ebc048409f813e2ff4684409f98fa3b3429985b71de231f404f815b0c3e07547dd810b02aa365429584150cfa190c04c86730cea39f46558a3d140224dc5378a6082b731f430f8db7057a075418083df03fe18ec608809f0216300417e81f1041e37bc2668617188e056c2ae8a830a65157633a86730c8639f46558a01126e370453042fd98fa187c6db82bd03aa0c041ef81ff0c76027c5b8866305f90c06082809f83aa31f46008dc3060203f42ae892d0a26027a2aecdc90c8619cc33a8cab19e63e0451e853f0ab90c0618085329207144c4814301887a075463e83010c3e370c7dd81f1105e04426e4c6751129370e63e863b060207c40f181d5057a36dc30f843d1b8603f407a83df1e56307410685229b8714cc0ea8c7d06022a9431d81f10c3e0f3c4fc4aa58c8619cc33a8cf31f02295c04d84879b8629b21efc63b114e311c074430198fa2dc4330901b060214ac21e8aa48603187c63e82bd1b6e18ec7958d2903aa10f41808fd913f21a3400b80370aaa185c2438fef07be148e1f78532860336dc63e82bd087a18ec2918301026a08d2291cc7d087a07fc299861f057a03c431d8101183a3cac291443d8b6e14ca0eac5d117a636dc63e8ecd057a187c69481d5087a043407c8dc8887b18ec334901b0ba23f6412c8d0b08b22efa0eac63b0cd6406c76685d1057a187c080810501e2262c6f980851dca0754012885d087a121a63ec0910ba22f4c63e80910ba236dc30f8c1918b634a417286631ca2043407c898b1996171c7368e7f080a2efa73fc5d10bde0aac4ef8025195d39b62e8810d01f2332c2e3840d177d39467ec80911c8637fc722c5d1115a17bc30589df19a5390e2e88d5b0a322efa63ecc7d1c730244719c5d117a531f604885d11b6e306463e8019004200942a9898b0b8e021412a843d195e37fe6b28532995f3824657443d881a237421e80b098fb30642e8810101e2262c4ef85ee85fb03e4086861f004e313463e42038c760d7c10182fc9be7332c0138e0b0b8d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c66b430f818a3012092c54302490c161cd8d8285f7084418241f38ba207cc0428be284d3234425f88c680cb019466c40419dae010212ec3491d25093e62c830f11410106020825d049d097e187887c84bb176459c8e950b5a29e481640419d2a010412e824f133e01020b3c5e102cd01060158ecf175e0104127800f0512186c2ec8c5104be0c4c17d86430ce619d46559023140208fc2d68bc684bb16ac2f085ea808300ac020415ba03602c2020c24f00823fc44cf40418bb2093c020815b14ba15c20adc041049e17642d68a7907460edc48340418626377c74a831b0626093c0a7815b203609742ec828920462cdc2d68315008209a218dc24f02b63d042a285d30c76186c80d81fd0cd6171c334835b085a26dc8148ef28627056c12782ffa0361562172d0270c99020605d8080849f0b94189800f02b60b9412785d90636186c6c3902b05fe40041a8433f8c36401430b42ffa03618ec1ad80e505fe08444ec424f82b618ec172861b1e8215141db83a3124a185c69f84cd03fa095c12788ac86370b9433e83138c8639646e642a9807a0aa2188c6731add0c064bc88e31da225fa17ec46b19c10b96007811300560b9217dc6430f910b963218dcd02b618ec2cc8d1f12060bec18385d90b5a237417242fb9e7a0a2433a847d0f3619343c88735091e289a17bcf950b8d0bce1db83a30c450bbe71188f306fe3a9a176c47517ce36a45da810e85cb08e45a8803b0ae50b862fb8b430c990b7677e86e4859b18e43fe8d6a855331047e280a904c10a262ca8e73009909f62e8832e841f31340e040518f320142106ce010b162dbc2cf8a2e820f041c43742098aa232bc68542039fa614e20fbc8cb07ee22d20fac4ad07d507ce31b832f0a96164a0f8c5dd0cce283a0f1c2510b3612420e2ca4514fa0fdc53441c1983634c20c3c5dd055217ba0b8c171111905de2cf85f081fb03f45594171897e222a0b7c6751391042e08589e90c5227d2085c62b0c5a2b62083c86b097e21a2080c5d11a16171c305801e81fb12ec555402b8bb20c02007c00f0b3a00aa07ccac507262aca015c02b001e18dc07c82bf068a187c18d8f751cb603f40808c19004a15342c488f7194500ae0158e8701f21d2400740f9820e03e400782bd0c3e0c44102890b084a04a480787ce820f0a2400740f9801e1674083800f0c6e03e4102810b0202048c2d0902e8217041c07c816f001d03e6007810701f20bcc2a6810a81f3003c31b80f902163fbc78b86110a9a197c71a8d9a81f303e400781710562380451a851c82e303e4300800e81f303e40b8810102ee041c00782bd0b1e0ac46b283ce82ef04140b8c0f9001e041c0b7c20511e904367948de904960d82085c6370b4237a47eb858a820f0c6c0158e87062203e6820800e81eb176c5df40138bb62f4a007c00f0025036e15985ee801f2894007409398ae2faa00fca13013d004e6ff800f8026003c15f8bff1832007c1a68093078630ec0a781770a71024e00780131a8100d60b78fea801f007c00980930026301c06d801f069a004c30f8035057a18ec10181f501fa042c5b88f2b020e03d40f180f90b6e043429582f301620f34007410d8c760f7c60e8fc681f3007c1a6803503ea14ca01ac01301f2078c0f980350c7214ac16d85330b6e043403488dd046d043600980f903e600d400f85330c720e54179403581f207cc0ec8035003e03f401580db003e05c4085880d05b903e601a801f069a004c17280fd020e043407c83790a650436015801f021603f440682e101f3007c009834d0b860b9201ac0db003e0d34009861f09f200d415e863b03ea03f40858b711e56041c07a81e31a4a18ec1ef8c1d041a083c2914035803e036c01580fd006a07cc08585ff13ba076427c80f90b6e14c428a87c11fd503e61dc88a50f762eec44181f709260bda01ac013003e13e41a6861f05ca041c07a860f05820b6c5e2803518ea377429985b704622a2433540358cca00d40c340db803e004c0498c5b1c6634a2049c34d1e6e31244a54035806a09f4117401f812633440098c0701f2024c009801f057e2ffc60c81f103e6078c0ec83450056043471f8c3b0ce2364c50a896301b60d740e085b700d2071470d41c187721eec4108bab179e2d5416682ed13e5036e00f8013012603e460c82bf068a2ffc0868e3f03e230ec50a81f312c6036c0548e1b00d20a82086c0131a82007a07ccdf5020a00ac7438e910125035610682fa8127024c32f801f002634ca049c61f003e0afc0098c1903c62ffc1a28d791945007e009801f17fe1c8c009801f17fe184c79b80930c720bbc0e0401f8c3e024c6b9852b00262a0406a80f9057a080c7dd80b111ba23c42db8067047233040f8801f1e4503e606a80930c3e35cc5408639002614cc2db80f9020220ba07cc61f13f23f640f88037041103560498a810a56004c33e8105013206dc07c82bd04062374058853300ce035207cc1050126043407c8a8108ea18e4009853304e20de41e68b1d0b6e14ac17281eb8cc23ef2049c093020a03c4080861f05fa01a42db81eb057a18ec1898c1d1b663cac1f741eb81260404082833f05fa01a400981ea85fb0bf4299433f81260414080864505fa0ca6322853285fb07cc2ec8b3685df092c04f42e38b6e270a031c63b1a3e237403180b085bb) (q (ReplayFast.packedGroup 6 0x81a158c145135503ee16489c681d3184430a80e8812f025c31a88b6812f025c3cf800f01f6025c158863b2036347c058887500ce1e4a158c09717620d945f682b0812f025c07d8e86872b04a4708438b85920374209430183b60c0207dc0fb0a9a155c183833702461e7c322412380d2003c31f8545024614d41e185a710c22bfc65b83a9072a15bc798846281f715340078557060e0cdc2db858905aa0e2c07d8ffb097e179c1dc894b208d162619b85b712960c1c2a683370b1216dc2cd8ef11bf6003c04b8483192a0614707853d0b26255c0ed8e770ac1164e33b893f14be076c2c9459b8a9a37ec6794599935a1f344d0459396ee2d2a289c63b0a25163e0348e5d1b1a16dc0d88f331b420a8a2b8cdb9188115362ab83070c760cdc2c485b7020615c416a854c8b1301a42c2ca3511ba14d22aec63b1f0a22b229ac5a71ed9104e102890a84bf2aa4550424f880a389204bc00f012e19cc12f879f012e19cc12f863b1a3e2374605824f0a7e14d433a886718020c1c103887303b6173c44442078c760d6c6304097801e025c3cf864b0ce619d418385570a6a025c103864319e6325481186490efa298207dc1270c8203bc07d802717860f3425b42d5858e07fc42e420785aa157481b82c7040e217216ac47501fe1874320806100860c4a04bc2d50cb6025a16ac0970c8635946e64097812e0b5419b86451782197c19742d5801e14d46008557060e16140348589196e19d43398aa501360b5451a85b703e62a347b68db1082616f442145898b0a155c18383c3154916162ab82b11549025e815853518020cdc2db80ff012e192c5a283111cfa01ec81145738e120dd2091c63f040a048c54681e1078515c603480350cd115ae1c780b08abb33fc27d90088a9b3c1c2a683cd0a65153607980268a6b0abc2ee85350be51516320812717f2368a29ac5b7066d12fe8088069097e216c213822e8a270d6c3ed44bf8c82003c0918e6a84bf097c44d449380420b1c0ff89a8880f3ab404a401f8c1a184400f4215864a024410a8c0b0556156210ac091080e08542498d651a96253a249c0ff0649101e10a80910c8635946a58820842b02446b285d51816352c20385eb17a63c5c114821488d307ec0e385cc88c707ec4f58312884b14645db43df979621ea1e8c3d1168e06645b643d1832206545a943b780d2050200fc01f19a50e3e2ea8f4c86c31014058418799ee061c1b043378aae14ca076c0ed1c82184430583370cd50c9610585571bfd08561ed81bf842a06fa18ec70708c50c062c28dd6841738e403040538b420f4413e8ec10a96082c02942578086337408740618082018412b8675147d095e00780610082290433a830100c2010447c8a591306095c18e830710fe109453a863b0b32298c23783251fce280a192c14517ee406c3a880630d8201d40b4431d98020c040208061071e40ac44e4257808201844c1830114b202444b6825712720c745dc8a4d09ea175c611889d05ee2f9c6c28e5701e6273c77542f78c220bda12bc0911f860104030830114b2260c4b68263064a02441c784f50ba22274267810301e62f74306898b0b8e361412b89ce871f293427482e0864b25b4048898314060d445dc847f14990c0633a8300863b0754501430180820184154c6730f3e29aa150c2a9150d0186007806106221e7c3218061060221dc18383b705410186007831d00c20c0418382a11802190c64a8e7d07be0ee42db82af140e0e3c811431d8cea26cc030c32500c240ac1504061864a0c0418382a10c86003c33e887500c20c72192c32506020c1c150879f076f11a410283b7056111a60208328884b0fbc05484910ba23d8403143ef8c7619a4709851509cd0c9633a8301001e0a8431d8879072630043258d1f11ba1e7c605824f0b321e6c67a430186020c441928301054219d48158892864b0c041508c010cea0c4451b901b001e18ec4bc8d1f05c202c425e8a391126144c7804301801e0c0476682a0860319d41f782a106021094600867309260c9450082b91dbe408c2ee82af008232cc29943258542124c29f8c01008212fc15c8edf064a19f41c885331b0a11a464586e919c218947d58932897f40ac44444938c8632ac81588a087df19d4180842505423004020864307de0ae42498edf064a0e4c71084b59f5624c2192c3251bf1124e6558a510b320e4c5058a6687df25dc1f743259bb2322a180c675084a316415086430c760c044bd8325123e0d2c64a432592e6190c64a867d092625f44bf88e306490c0662c8c011e9e19cc3af898118ae166418044258cea1092249c61d08ee3d7c33643ef93f60e4c1f7442583ae1092248c63b069510961508351084a18ec30e85d11c0622b223fc5d11f45109621289fb12f624c415c81db1c5a2ff45274425854230041c9867307de11fc21285d11ec111fe6008bb91c9a282c499902310ce203c49a4425a0362604031887287df25cc726892a821b1f4c08642098412334a186c9c512fa0c344b343df808214ca1e8c5d11a1d0a8604885d10082190c70282a0879f16544e1804c878708141db43b98b6e2e0a1dbc0691e350e562d3806907a10e3e0ed807b16350e2e18a9010870f13bc1c343798c220e2a1a6c47912c10d2e2ee8a0e868b34547f640e59a2a03921a1c00f1e190c6e29580b08627) (ReplayFast.packedGroup 6 0x119c0af816116b60ba47e48b9f0992110c18e82a688cf032458f8ba10b562e6c2118ba3019e2dcc29680b309c21a6439884668b57173c5ce80d1000602ac57c837d07c60f5c2d585f08b9f032458f80cf16e62e8c0018ba115f2173c5cd803b0bda106c20f8b9f06fe26dc6ba8eed0b9613245ad8161031217cc0a580d701b23c845a784af026a04b22f9c6b90e6239922f6cba1088a033c5b98ba3000633f439587290e261c6c34983fd00120f1c24d85e789462d3c09a82ea87fb032458f80cf16e602cc03f83fd02be058426485d39f922d6a2e7c0cf16e6032458f8ba10166108c0188cfd0e561ca4389870d0d2635f41ba807f169e12240af8e62867b2e5c5c0833d1926070a2a2cb5b08c33bbc5cf43fd816601fc71d833a8187126c1bd404f81922c045ce80b3005a32ec342868f0d121cc45d0870f19f6126c0658b73019a2e5c222804f016611842328b9f0a3e1c145ad806f0312030c5d44237819a08da001cba1174a000c181c5211745000e5d28303173a000c1878b1e879300a43448e52861f2ea41878b9701a22c040698b7317420ff41e4430f80da013c5d0828d018e0c3c3958b730d12033c1d8cd071601000e0018ba4867b2c047c58b8080072e8422380b308ca032c5b980c916022e8405983b100050c0e19e8303163e0ec606683b086072e9419e8303160203441d8c371172d0c0e5d0844706062e5c06983b086070c0c1fec72b07731a2468343b187722e7c0518ba1088e02cc1d886850d1e1d4c398845f083612e4264850687630ec45b943b99742111c1ae872b0d120dc45cb80cd01a6034458f8b7316020ec60148e5286e30a345d4435d974202cc22f841f163e03347c38b96867b2e845d2844700162c7c06480cd01962e5c1818b0116e62e84059800380921cac39386891a32000c65d43039f0e2e82005cba1174a111c059806d00162d3c02581990d361a94393875b08be106c20f8b9f09721324282806789422e8a005cba1174a111c05980ab0152002c5b980cf1f1e2c045cb802919763e7c347400b80da2e845d2844701520c0c24d833d0e0e3464024800100162c040688b9700ce2e7c20f808107fa098c13582670b762e046aa8b9480cf0124580806717dd0cf65d080b30d0a1c9c22f8423083e2e6c5cf8bef07c634145804303974a063c0368ba1088e02cc19e869b1d621c9c264845f0836107c181433d833a012458080670a6e205a19dc2e9173d0c0e25c8b9e85d3057c0b08f2716b5097636c8b5a84533f344a2421f9eca321a0dfc9450cd50616492830282d708a40df410b88da2b2a019c5d314f6061400789b50772288412e8acd0cfa3edc56c8ae308de05ac0ec803315da206c2a2853b13ea042c565416b94f6003c12e8acd136a256c10f891b0b9e0b6437786f10eca1b7c35f816b1572061400789b512b60ba45ed416b80f620741b8816a85d30e441d88f031c6e2bb212eca7b030a003c4da895b043e246c2e7825d05b21bbc36f82e9033a0dc440e881315710ba610f891b0b9e0b64378873b0d7e3dac0b58ab900ea2cac1c88b2119da143c571425d830a003c4da85cf03b200cc57685451d2a27d41c882dd08da258c571421f830a0ee4510821f0c1e3eca10fc00f136a0ee4510834909f229ec6ee8aed0ba6256c0ed82e90b2a0cec1f6821f04ba27d47708c0b15e10cee53d83b914420ba42ca800f136a0d2427c8ddd15da174c4ad81db0b9e3dbc766832113ea2bd47708d7915e10ba600789b5077228841a484f91bba2bb42e9895b03b60d7419e833b07da3dbc4e18ecd064227540e682e913e90d761ae85588773174c00789b50b9e2a045768033190e1ba437c895b0bce17b4578823f077117b61718a9c8bcf003c4da85cf15022bb40198c870dd21be4377876512b629ec4fa8bf11c9e08ec5788cd30ba214ec47d45d39f562a722e7c097001e1cf21cac475072a37da056c0970159173604b896c861b025c18689a713d20c2452f45cb89be38222e1cb87191516a65148337151e19d42d48a9085f7182c30982fb164d16f609689e5025503f607e8aa68b7336c42f645b18c2e306c0758d4c8b43313436a458b97fa024431f8bfd0122371c2d082050b150fb62d885b707d916c61f685ad0a6516ae25387888b4f025c43843ed838e270c1f643439baa0d0a2cec86f047e223a2cdc4a9095e306a255c4ab094e306a09cc4a502720a9a252c443083a1dfa19ac3351b2d1146353870f094a11447b88e548b2700b465d8965017a2dd21c4c3892041163e00b8a328b130b24625429593ba0a522c2cf3910dd03a630680e88adf2e742288ba4812f003c04b454da07a36721dacc1b0ae10a0678383cd1be10806100828081f7190407d412381de06e204bc0970f3e0ed204bc54d076a0c1c04b80690b0a191204bc3b50a8a048c04b899080c7406c03144e3806a3fac22b84e28a9b048c1da80970a8a21fa091c123076a151631d8d1f1001048e1da879f024514d627a8e2e82470ed404b83070a6a16e446a8545024619122a2c307012e0ed429a85b90b1e235229ac0971bf62a6a1dac5350b6e3c3c1da45359aba373225fc5d90b5a29e45c69006876b35741da44638a5620021dac0971f010cfe23b88f317ce0e8c492833e87430e841da892488270d1c74c43c38df20ee673a8cee87530af469443659a2a))) (q (q (ReplayFast.packedGroup 6 0x126c0338b4f0c662e64145806480b70ee43aa404f9742001c5d28447000602cc294818f00fa2e6402d8b4f009e019e0038067174901f60038ba51742017c05f8369172e034458085251745017e0038ba5031e2e8429484470d861d4c28340399742001c5d28447000602cc06480cd01962c045cb8b73009214a401c805b17320da414580bf0d863eb429b880880b7063c319849b009f14143ad86cb034900e65d08007174a032c5b98529019202cc5a78fdf0d8e1a240d5400780062e84059805f03862dcc11b8007173601f45808593005a1a14343868b0d621a4c36480e716b600e4270805b034a2c7c28f80cd11be2e5c264836902962e6406c81d28073001c5cd81c300fa2c042c9868f0e62017c5d08087163e03345cb803911be147c19d4039810e2c7c0e1803d000603840038b9b00fa013c58085930d0a1c1c01c8ba109920a9c5cf8385124e23cc7bc40e7800e2e6c0e1807d1602164c34287070072000c5d080eb02ae1b640cb4087800e2e6c0e1807d1602164c342870700722dcc0018ba102c20ba45ad8b9f01d6055c040c4c9054d01f601c800703862dcc00180c9163e01f40b08b5b01d634d40ab803711e6045a01cc00717362e840af803901022d6c0af80071736000c02f81c316e608dc5d080b31602164c01683fb0d0a1a2c02d8b1f0d621b2406681a5172e147c1b488df17321324319814b01b22d3a040c15f000e2e6c001805f03862dcc11b86130c1e18545d080b301522be40408b010092164c1fd8689163e0334027808701122e5c10c8e07172a2e7c221869e8103057c03ec00717362e8401cc0d101922e5c58f842309c21a6439887731751001e5d180e71602032458f80d1172e000c02f81c316e608dc5d080b30a5a00e40af816105d22d6c5cf812b09ae110c0408323067200040038245172900e60738b0101922c7c001805f03862dcc11b8ba119ce1b2c398807d00720df41bf8b9d173e107c67e407d9742070c5b9800300be08dc67386c50d2614b40738b0101922c7c0688b97016601f403f81c9083e0dfc5cf4237831a062c5cc81d38c662d3a01cc0c9163e000c307861515f200bc5c080e10071039e0e18b7300be2e84055805901ce2d3c0c58ba30a5a04c45ce837d07ae0f840d5868b0d1e1b24398877503a62e7c1748237163d074e5d0844306b904c6251877a81cf000c02f80e702620af43198b9903862dcc02289251746074c0af8f7707360e8c29941d3831a1f0c5d041c384e22e6c05580a914fe2e5c4268b1f019e2c04001860f0c2a2e8457c8d070d0a1b5c0e1841b083e2e7c1bf86810b76038402280270daa074c5c082471729072600180a904c609ac1338b81172a07240238cb904b1070e68386870d2600a4001860f0c2a02cc0548af90ef2070c03f826304ce2e040af8b950392011c189825919720e8c15f8ffe84e302ac0548a7f172e213458f80cf1602000c3078615174202cc57c84230ef2098c1358b8101c2010c36a831306e6155c1cc419789920cd2095c0030c26183c30a80a915f2098c133827080bf000c5d0849b00be2e6c1398b0112ca1a14345868f0e1e1a9c38386c90e6233ec5ce84ad17462d3c095829317322d6c0cb80eb05f22dcc1abce890992137c19ac2a7173d0be62968775094a057c36c8b9e84e7017c5cd8ba101a203240678273172e2c7c5b98b9d00da108c2568b4f0096062c56f8ba884e7017c5cd80c9163e00c45d08423093633ec388871b0d260ff2138c219172906ae64d8b0080bf2e8402f812188922ea202fcba300be0484001860f0c2a2e8406880cf172e2dcc29681ab096e0df41f189a30aea09cc5d441ab8006183c30a82f901ce12b409a82708243017c24d800317422c040908b730a5a06ac5a782f901ce12b45ce804500ba1b243a184c309120d5c0c48b5b1c2a0cd21abcce70667057c18ec00f022d06ae5d0812116e604ac35787310f0904ae24d812b0005048624d8003015602a44268b1f1a0e1a1438786a702422d3c095c2931b322d6a090c49b0006184c5d080ab05f2039c256812b173a06c40d587cb06f63f3c1b98b9f066639bc20c405f8936000c309860f0c2a2e8405580a915f22e6418e8b1f00be2dcc0678a7f16022e5c14580650326065c5ad8b4f095a2e7468386850e1e1f2c1bd8373173e172c2d8841b06790196580802900da02cc637405f97322e8c02f8b0101a22e5c1b4828b031a0c7458f8ba10a5a01b44a188050fea01943d5405f831a0c7458f806d0936000c5d080b3009200a45d1852d00be394c342868b0d4e1a6c364828f06ae1a543ba812116b6057c5a783391a6d0c765d080c9019a032c5808b9716e60da40c6878b1745017e2968ca71ca5000e5d1831d1602000c58f80cb16e62e8429680cd172e017c34787310677031c5d44003800602ac054833b16e629fc5cb831d16022e84683868f0e6233545d4446188862e7a001c0ab000602a419d8b7314fe2e5c18e8b011742106c20f8423173e2e6c6ba85bb175211241468d070bca1a1219dc31d160200a45d18003174214b472986870d161a3c34986c90e621a545ad846717360cec20d841f08c10cee5d080b300fe117c221833a88cf0c745808ba30052394c34787310d0e1a4c5d0852d00061384252833a863b2e8c0018ba1016603240678b1f16e614b42d58b9b0846) (ReplayFast.packedGroup 6 0x3fc0258083174e17c410e8657153230041928289152d020e1158b971752031c224828d0cfd00ee5d18ba100ca00e45ce8099174a148445480ff010600ec5f7409982b223cc6154083973e2e943d08a9316ba36d201dcba3174200e45ce80650912126c2568ba50a4222a426181330e7e2dcc3a98718807301945d18ba1091200041e28083093611d406780dd016614b42908b73174a309c63f813318ea12bc5808b1f036a0264014806702be04245cd803b173e24940278038819f020c23a83c51859032e02e81310d5a2dcc064c2931d122d6a059c08309362e8c5d08065091222a426181350e860174580408397462e8403285a9093e128c24e80b3169e041407f86a319f22dcc296898f11fe020c27785330c760cfa041ca930a262e24506406597462e842448065010603245cd88f3019e2e741f585e70132032c58f40cf87ca2c044b2868f0e6203342528b9f0972106c5d484490efd032e06488f31736020c0328ba3174212240658b9d07ca2c044b2868b0e86130c066c521174a116c28e40cb81922e6c5d18ba109120f1467d83eb0e2a1d0c261852d16e604ec0be8f108193020c0328ba31742122400083a507360f9c1f08b01173a02a458f8ef71f8a2dcc07f852d01662302054cd070d161a3c36487310152127c2518ba5169e1a8c5b9852d0d2a33f45ad841f0b962e7a054cd070d161d0c34286a700ce130c5cf852d0a422dcc5d286a30b9601f45a7408380ca2e8c5d0848900022be424d8cff01062e7405480ff021203dc77386cd07362c0402e86ad0e86130c2968b731dee05b458f8b5b00ce0a4c5cf8b4f01923ad42de40a980ca020c5ce8cff09362e8c5d0848900023f1458f809917360e6c1f38b0100ba019c3568743173e130c296852116e62e942e581b516b604cc1498b4e813333ec01884230ae5020e67f8ba1091200041f283e116022e6c4798ee7005a259425c8fc50d0e2e7c599870b010501965d18ba1091200045d3806501fe026467f8e611f8a2c7c15183cd1be2032c3a1868b1a0e2c041f1813b11e62dcc29680a88197126c57c84c3098a148403084ab1749026603282a300ca026442940ab886e32f464040a99a7612e45998ab31802082a04cc06501fe2e8400083a5092a125c6a383e3163e2c0405d8d070d1e1cc404c8eb7173e2ea420f8c208133395c0008af918ce386a032cba717462e8400080a901560eac04c80cb07c6301c03280cd0a5a06ec5b940cd91a630042c5820a80cb2e9c5d1803500ca2e9417584a1169d032e5d38ba3173a02cc32b859100c902ce25182eb169d026605480ab075601145d38ba31742122424d8e61013202cc5ce83f1088a003c0878c3101ae037c5a78b5b032202fe4c98c8e816700046a38b1f09362be41f183d3160202cc683841f0d162e7c3a18d8f098a130c60083250a5a14844368b73174a05942eb852e8133398405480ab07360eac0228ba717462e8407b809907e23b6c05980bf173e107c58f8ef716e614b446688cf0b2e234a05fcaf90972363c66585bd0585026607b8e61093602a4055839b075601145d38ba31742122400083e307aa2e7405980bf173e032404c8b6b0161026620680988193105c7048e11199212ca05fc37b083e1c5458f87431dee130c2968b72816722c445a8597116502ae5d18ba117360fcc47983e909722e7c20e88af0a5a14845b98ba508b614747738f1081532e9c5d18af909f61bdc67f83a50bd2333430684cd17360fcc32a800f00be0a6c08380a9170208740e38b97172a099c58f8183198502a62ad88490b0902965f78b9e81473bdc58f4099974e195c2c88993010f0134019408386ee0e5a03ec29316b5019e6588d0680cb231446188c880bf044c08780e30931016e5808029008a126c1c0838306fe0df44ce8b9f173a3d1c619404f808a061414c86e10ab206ca01dc49b15f210e41be8b9f19ca2e7201cc04515f212c436a8f21067a106c6ba402f87c600ec35180dd1866045451887d90b360c12005c00f0225001e20f845e8007003c08a400180022c7c0648b01000e2e940058b7317423e6c64d4001800e2e940058b73174214a422380b300da00e422f87290e4e1cb434986c9000602fc03f8001005e00a468c8b81160208745cb82a50105000e0058b730006057c024c1610ba500e65d084231736000c5d080ab0836107c70b8b9e8017000c0038ba51d122d6c0ca80a90156213458f806d019e2c0401480d3172e2e840038ba5088e0dc44ca40038992002c01c8b5b00922c7c0b08b73019e034c0018043045d000e00184c9001600e407080071ad20cca024c00700061854264803909ca13c4331865f1ad213ac005815f01c200f404c8f7905be0afc49382c1081e0a8201cc00b02be2e840038ba5088e000c0758bdf02aa2e6419c819b172a00e458f80c9019a032c5808b9716e6029429483690d92239201cc0030016057c5ef8b9901d6055419c8b95000e2e940cd8ba1088e02cc01c8b9701a603445b98b0100920f247c640398006002c0af80eb02aa0ce45ca807117be2e641478007174a066c5d080b300722c040678b730a52017c1b481a880732e840038ba5088e00a47c8400b9742001c5d2830300722c7c0038ba5009e028c005830f1739013e5d08007174a111c01c8b1f009e2dcc0678b0101a62e5c02d80030a0a)) (q (ReplayFast.packedGroup 6 0x14b45b9800501ba04cc0014005969e2e845d180070a5a2dcc0028ba500ca2e6c004803b173a128c05283e71602032c02e84c90d5a0a4c5ad84df173e1ddc033841b014502965a78ba3007600245d080070a5a2dcc00080e707e100ee0048ba100ca2e6c0038ba30a5a2dcc0908005174a011401c800107c2116c062849b19b6301c31b80a51019001e0028ba500ca2e6c5d0803915f2001c0678b4f024200ea067c04501ba30340998c750d46045432082bd075212a42d0403b800a2e940038065173601145d18009000200ec24d84a3173a0df41f08d1d0c6e3c54052c123205d00ee0038001018a2e7405281910075032620f8b1e818b00145d2806517362e84004800107c6116c58080c101620a1c373803b80762d6a052cba3174230940088685014a3e2458040a5800e00040734007801200e45b9800701a2033c5a740118e1e1a9c1e38011023d001e5d08b73018a00145d2806517362c0405280ef163e341c064868f0e620ba45cf8443000d03be06280011f8a033620d842f173e110c64c40a596022e845b98005174a01945cd815f0192029458f40c9818a00a468386870d161a4c364807f1b4e1a5420d8544814b057c5808ba3174205cc5ad81890f8500165d18ba1007203240af8005169e034458080cd014a2dca066c001000a2d3c09981ba814b063c3e140058192057c5d08447174614840cc84a1014a2c0406686a701de047c5b98005190902965d184a1023603240af8ba10a4214040328b9b00120f8c5ce84b3014a230409d8b7281932e842238ba30a4214040328b9b008a002401c80c916e630345a784a101de033458083e3027612cc46040ef89420664353875317c214145ad84c91d1103360608ca88193002401c80c9001606741db40c980ca2e6c01c80dd0131020665f872a80cb2e8c5d0803901022e94290844700ca2dcc0648b4f01a22c044b28f630d1e057c398809d0efd0326223852109421c6406287570eb61cb4365845f01923f7a032cba101022e942238ba30a4200040328b4f094203340cc8b5b02da3a2426481b50a0a04ec3aa8b010d122592066c081174a2e8c5d08065169e128422385210722002401c819517c202bc35786ad173a1d143ad868b098e14144b284c909962c045cf813b07ca30d44608ba71056343445d40658072000409980d1036a01945804081800202045b980cd01cf04ec0dd40cd800200e4004839101022dcc0668b4f17422c040328965036a1a14353870706ae2d6c149811d09360b9c70d40cd8d4603440fa408187222e8c5d0800900722be429680cd169e034458083eb07e6259461584ad0d0a1a2c264870719f21b2409c8081173e2d6c1c28eb709b61a542bf8b1f007a2492068c0dd006e04d400140cd8012033458080cf80d2062c5d18ba10072003c0898ec302be035c67386c70d56301c08f849b1019033608d8ba1174614b4062819d007201644b281410d161b247ef815f001503260af809c8103116c3828b9f01021472063ccbf160102be4898cfa814b031429484510d863f7a04ec0010836108c041cfc5163d01960af817d07f62c7a004c533001200e46038ba3124220842d68e950bb23a046348ba714f2184c30581251b01002601c80091746301c4104009893601945ce80011746020c58080a5083602743568ba1088a02bc0608b7300121c5c3478d07163e05f40dc4009883601945ce8045007200041bd83c7173e00246bb8cbb163e1a1c01d869316b601fc149815f181a2d3a057c44519fa1cac38986891f4a0f1a052c065173a00e40008bd906fe2e7c033837b163e1c5477b8d4702e61b245b9815f16b606246738ba081072e8c24d808300ca2e7402280390002309c035813516e6003c5a7818b022e057c0528bd906fe2e845cf8ce718f60dea052c0450072020c007811702be062c5d18065173a106c5d08cfd1df2339a041c06500722be407180dd0b1e020c6b182cc813b01745d0408381ba2d3c0328b9d1746128c2d44065808a00e457c8c9d06fa0eec20d806516b6020c04c802101ae038406e8b4f013a150c51d88370c6220845d1409d83220df442583db07b2268c04e8b9f093602bc2208ba50526132c35486b30e3605341ff832304c237b204cc00f1eed020e01c8045193a0df41dd87df0bbe2be404180ef0132333c2b388371852115c2e3814f052a37b44554099800203bc6048039008a327404c85650469026607180e1008a32741be83bb0bbe2be441b856d0b0235ac1ed40838072011464e837d097e0eea032c039008a327406f879906fa0eec2ef806509fe05cc0f28f5c80cb011464e837d0776177c0078cea807705b40dc403989122e845d1806500722e7401d8b4f01062c04060809906fa0294454810501fe05044c788ff033a02cc261873f0e861a9c34582931a0e325c41d81628167126c25083d708b62e92052c039173a02641be84951742020c58080c11746019401d8b4f00022be4296852116e62e9422d89a307ae30a424d80a516b60a4c356868b1a0e325c58f8b8102fa12ac6f881b4814b01140b680df17e6046204cc08316022e845d1806500722e7401d8b4f09122e6c47989650d0a1a9c04c852d019a2dcc24d80c88133259434787310d161d0c26184a509360292041cba11746019401d8b4f184e2dcc29688190316031401b800100d6) (ReplayFast.packedGroup 6 0x6c0fd400398a633ca000c001000600240088b9b00522e740058b4f01ba2e8404e802d1cc62c0402e8031163e111c221803d18da3de45d28b9f181a0444256838503ce2c42016c4f51ffa1132005cba100162c0400880491735002e01680030022038c6c28009001601a40148b9d0002000c00880e31b0a0024005813b0a6e116c06f80e10046005c0108af9009e268c1eb8b1f145629cc7e28c3509ee02aa016c11b0012000c0178b5b007600b45808037001e363408b402d96e600445cd80090006147c0008059005a050434586c90d2a2c7c01e8c6d1f8a04446e5810e807700445cd8009174200ec5808049824200c201dc037027600e6007810e805f00445cd800900722e9401d8e8919e223cc017813b16022e842238030807700e429b80028073046c008800900061b6426e81191f922e7c6c284c9005e00e40a08037063900e60088b9b0006147c09d8ba102722c02017c1130222010c60c402d805a394a014c01117460024001851f0052122427a849901c600bc5a784a31dc61cfc38786a708a20dec1498ba504ba2e7a017c003005213d4008849901c623cc7fe84891736002428f80010d462d745b98b5b025a04d4580802d017a32ec343868b0e161b241ba86950836020a014c009000600040178029163e31b401c8b4f01ba24047bc4039805e00040048029163e31b42f1800309ee2e8c0088b9b078a128c01c85a9174210d41f580af00162d6c09d80df0db214da01ccba30946046c0148b1f078a00445cd80030966142c68d8b5b015e2e82017c00100123f1458f802997422e8c0088b9b0012000c28f8445013a02ec018845f16021cac06887131afa2d3a008cba30012000c28f8001008a00a4219849709da2c7c0178b9d00722e7c2168ba1174a14dc2b780bb093e3a2460683d1169e00443938464805f000c01484f7092e198c32f804500120df402583c117b23ddc1f0802f129100e60048001005210cc58f800309da125c5d1851f089600ec58080d100162d3c09d8b73016e012401c403b88960024000802908662c7c683868f0e6201945d0402980522e82017c1e9022d00a60148b9d174600240008445007600bc39587270d12016c5cf8067163e341c58080d1001604ec5a78b730946062c0084067885e3f12017c029173a00ec0338ba3088a011400480030a3e01ac58080c1005e019422f8b1f173e106c6838bd907821a2c1f886c90e8615a403084c70936127c2518ba5169e172c3518b5b0d2a2dca035c029007600240018f9d0015019e004800f1ffd0196001851f018200bc064845e80b72e8c00480030a3e1c4c344837b0936128c2f38b4f16021a8c6838b7301de2c7a01dcb9d088a0024001851f000200ec1bf834d173e351c58f80bb083e017422f8b010e56019438980c2807712245ce805b00ca2c04060803b01822e8c22280030a3e00bc22f8b1f083602a2032c489173a2e8c22280030a3e179c2d484c307ce1cfc5d3870f13260f2a02dc49509122e745d184450006147c24d84c30e7e1d04387872b06f62e7c032850b00b501963ec853680b711647048e1908362c7c05d845e805301145d180090006147c000837d009600a458083e300d6309c04c813509122d3c0598537098616a439f850b0d4e3f2403e40299742016c58f80290006147c090878c80bb341c3478731016a000c28f812108bd016e5d0805b16020304040802e80b7000c1f18c7680970df40228ba30012000c28f80010042035c06e80df169e2d6c0c8804b163e31b47e28ba100b602cc08f86af0e6200bc580806b184e0e7c29b83bf1f5e268a017c009174200047e280030a3e0304017405b87c62c0406080cc809703745a780df16b60644037804b06fa2e8c000804f07c62c045d080b51a0e1a143538be1174a116c0588ba9050e340a027c0dd169e037c5ad819101ae2e8c001851f0166047c35586ad0d8e1a2c34a8b73184e0ec201dc0c70e5500c600480030a3e02744b2879d0efd00260018009163e05f43e2402f883610bc230845e8013000c3e2802f160200a40188b9b008a057c00181ad02da05fc5ad803b169e037463a86a314e62e8402d80090836107c5cf841709723bb41ca87d9022a07e4733403b9602147c5d08191005202d40048d070836107c342868f173e1ac43988ef50992385c2208464805f00c45cd800300022be45d18ba100762dcc0d6816d184e1b345ad83e3174e2e74222802f169e128c0c880d9017d00be00786cd184e034463a86a3005e0e6c02782308077000c27c8d508073062c7ef84a300221b0a018c03101762e82018cba30722000c27c815f15f200c45a780391602034409a8ffd025e03a424c403987f62e82018c03102be000c28f8039094612845ce8ba5007605b45b98fdf0d8a1a4c03f841b0842381c5cf403b80620e4403a815f0006147c57c8b5b0322036401d841b00fe1a4434b86b10d92052c7ef84c916e605fc5fd8c35086d00ee001803102be147c01d807f0d2e1b247ef8b73035a301c45a8675112500ee2118ba0807300c40af803b0e2a1a5c01c807f173a106c2108b9f0972132402e8b5b03221ad202ecd8f0972000c57c81750fed00ee0af80030a3e1ab436482931fbe2d6c0b68b72807335f45d040099a0e02d4688400793361662002c0691019000e01c8ba1174601945cd8045000e)))) (q (q (ReplayFast.packedGroup 6 0x28201ec08d00ae00f478384750c3a3e9c3ae403d9e0a3c1c22d861d1c4e0f6200bc03d002e034402bc09d0501005e00b803d01fe049c046864102ca11d430e84990206197c62080571b7237c2068c017007a3c1c00a8ce306fa37c200bc03d024e33fc24583b3002d00f67f88475007a12645f380d0807b00f467f80c90c82059423a861d0cbe3b3405b4045801e3f7201ec5dd008a02343688165002a032401e832b0aa900f601e808d0da201142a78b56808b023401e86410c3a015a00bc08d0c8211d425b8df706fa268c23a861d0da213046e38016807b0054046864108ea1874094803d008a31341de80271b720a0c068c00f01a102de05b82a0807b3b9c0b280c911e63f240698019007a104c54340d3825200e200acb2f16720234368854708ea005455b862281a3005c08740cf8aaa070405bc0190ae1023604680cf058e0b14064816508ea034c09380ff09160c547518499016e197c15080d1043a0802069c0d302120b1c046809481a70af416482c7058a03240b2810f186e00f4747408d811a0b1c164802707360bcc299408d858e0b14064808c819f0b1c16280c9019e023606981650bc602340218a8681a7006c0b2847517ce197c27e8df1186e0a82067c2c9058e0af430e8027019e14d470f8da8819f17740b2903b058a03247928bd51ff63e6453f854c8193175c00780c9058e0b2406780d5004e0e1478380d281ab175c06486130b8d034e792810e81a3088406a40cf807a05946b840cd8bae3c92065c2d300cd0326320800f0da2154c2a880cb055e059423a861d1be23c8408480c8819704a436884751bee03dc00b86411bfa116c05082fb05320ab405840c98bae36a436a8485021d028605084751f2e1262050c475025237dc3208dfd08b6008c0504017802e04a43208dfd07c20324007811307561874320812909021a844e18588802f032406581290c8237f455b80171e76003c089848105920054189842b1d89032e064800f0226125c176838b045a0b2400781130c3a0bb409486411bfa120401180170042077422d82050afe3ee2064c021004637c40658c3d0b1e03242ef8dbb156d032600b80210191032e06580cd0c36159c48440cd8252008406586411bfa0f840118df101e23a5c6a18f7a81970c5409480fb0046005c63c80210c8237f40ee845b0b06073c74680b101a608e2064c61b0742159c40340c59e16321c02840c3818a030a063c00b0b8602ba062cda90226268c23a8aa281871bd408940c1884e19aa049c1b11b190176049805d018240ac0484093818612f43c380c50122017406184bd0182013406386752036258c31d8f6f149226fc68f8061016207647808dd70a02024c3af40c78122017432d80c0818b2a0406240c395020174060804d01220fd406180c58cea13a2061c9630cea291c3cd865b12a628e202ec2f1012219d45f4805d074a13ec2ed883f15a210fc2cf8b4104f617ba02ec6431956003c3398067012e030407f806103b20b643748c570dde1d940268dd700ba030c44f8ad280bb0304339800f00ce025c07f806103b20b643778765009a375c06286e90df20bbc02883dd113e211c488805d15b9031644f8aae8187018433a86730c86031406180a8818b187423b8efb0c76306a061cbb30a022f9453040c181822a044f340c1874e39ec0618ff101860304321802d009a053c0838171001e0f7a061c0c10c860244026800f0c7621ec061810706023e140b840c3801e21ec4a78643005a3b340b882b91bd6076479f8060818323c40488e7b09ea096c17f80c301821d640bb40c3801e002a060c0910c76155c73d861d001e190c01680c1009a01840ec80431bd6017c15a82b907360e240e08bf50186104c05740c38c76003c0fd84930442088c1f840c18182190c06188f3075603144b18848818b23cc062838701be0e44063804d0c8637e401687690de6258c007845310f605446458170818f258c13440c58c8603046bf80c392c622e2060c64312c6203205fc0b10cd60a642f740bd82de27c205dcc59009a375a05bc39f1a7502d60078320816714ac0ad40af98a6223c33a888880830764020401380261022055c097052102a61888e0e814b025c741404f8c86013a051c4f10849027618a82d48133025c7544083812e25a2040c069193d01fe007831880fb18dc10640798c76039203bc5d1165901d62ed814880d711b40a28b891a8a3562017c02f1ce5019e6508c531359019604b896a80bb0fdc0a28bd71ab2322c0c686ef0dd21bc43b88c570df21afc5fb84d11aae05a42fd847108e60904121807900ee16fc22a869c80b708fc04b8c8b07861ba202ccde7064d01468058c531439013e01682148017314c005404b89ee3f92024c62d021500ee0fb88d8806f0c244fb4031916a3b64432402f8ba216e40fe40158c3630ba009c013002a186c40d8b8d0c22184c305854900a2054c6a484031001005600a8fc1002a26bc2ed84f1005e00c421e85db087500c60a8803718a100be27885db002a00bc6bd84df006200de32e8609068100c627885db005e35ec201866503d6143c2da8c02802b00542ed8403177d00be30f8e28802b13c42ed802f0cca0cc419680151a9100be2ed8e470c0e094c4d784f10bb63c7438e402d801e169a014c61d1d9100462ed85ee801706f44404009804a) (q (ReplayFast.packedGroup 6 0x33144e9406f801e1f5402a80851502202c03780711d9a12443f780a50f7901560398054810b0034339880880e7003404b830b0fcd015600787d4801b003404487ac801b015400680851c561e9202ac08500aa01cc0458e2b01a9022e03680711046331447640739bf638ac3d34055801e1ee470287d6801b0214037807301161af435d86ed18ae1be400684d10a022c8a006c085001e003402a88030fba0f743f88855068e1fa418b8b5e8117015404480d10f4502267158084801b003400789631e150036045808500de01b4168808f001a02243f787ad068e02dc3fd81690d7a1cdc6c48dc50ffd022633b800d801a023c264806f00da028442a80890de1003604580850c32258c00680510fd60d1c05389ee801b022c06b82d1001a021430c8347105a029c33b87e6814f3a6426c8bb2811f01544b187b500aa19dc3d9408b80aa022c04789630cee1ed2047c08f00de01b400789631abe019a047c67701170154037806d0f66003c6af87d481131afc0b44085902a021406780550f6e01bc03680890ea21b040b4408980de01cc6a784d11c7a20c202ac06f00e6015404484f901161b6c62b86f90ed6023c06488450fe6353c1a488310c3a2a046bc885710b2217a045c05501161f4403680711502215c41180c28117022c047c9630111022e02a808f1052034c039806d108a029c3a687210ee2037442f87f904a2308c42b80d9011610a41c9881f080e20c206ec05502be19e4044885902ce215a06cc08900da01c406e408f81a601540af8679011201b4038808f0fbe215c06c8845014e1d343b8885910be094406ecaf31c3d03660478151188a2c3458484030491034e02a87f300aa022406487010e9e033c053c05500de01cc6a78831002a100441c408980aa2054042c67710a101560698c0700aa19dc18f87ae80ab021430c80891006003c00680548113202457d87bd010a053c007806f00e601b403887d5001a34b43fd8d4f0f5a1d2c3a687370dbe208c40581d10b5e1ffc68684bb15850216591874701ba2bec06c808516123aec317800f0c32029c06f85171d7a2cfc60b808909ce0b3a06fc0dd15f603640428b09014e3aec317800f0a3a13cc06f838d011210c405f40df86f2186403780710c2e037c04b82f516c1037e038806f16d20b3c7eb8b590b4609bc75b857d16c5029e06c8afb01ba0214038806f16d218bc00780a701be00342e440df80de01c42a5855304de3adc5b1857d0aee2d645b382db042e025c5b040a7810a2c2475d800f0c32145c00681df09fe060c66340859d7618bc30c806f00da021414b85c50e8e3b944a289b709b6022428e8b07161e129c69e80a71615037606c8b2309be037c0ae40d9801e186406c80dd0e8e2bec317800f00de01cc0388b65052e0a740068e2481bb05e40bd80dc81b31d1c036807300e22c9458680d91b210376006866481b30c5c04b8b3481af19dc3f740d381ae0d3c00780d281af003c00680d70b6617aa06bc7d701a638ac1a4806d00e21e943d483dd0dfe1b7c41180d595021ec2069c00d10790346037806d02d1033e4b1884481930f74061c00f0fc502de0068e02814b076c58140a19006258c404402788f611e46118109004d027619b8065042a015c3218675013a0284339902319e6026c09f848681430c9402b8ff12045027604e86751ea5027603282150122023404a852b19a233dc0ef81e30451025602b9022811b174404840658c86003c339806480af19cc022c00f00ce076c321806500ae02442dd80bd056e38b40224057801e019c0ed809718020b6437787651bae362c022c6730cea190c5368bfd195500f660080970c9a17e42fa8dda8047173405289b0803700b405a81b716fa06841928862802b00540c3801b02ca3dcc00d85d71e4a187431c84750036075460d802309de3a9454f8d388047006c12885d70a56077a00dc017002a006c01184fd1c9218e40078dc50b4a030a011c1652076005c718813680373fc401e804500ae006c31c80170c3a023404a8023024a2ca204ac5e100ae006c013879907461efa00dc01b1be1023600b853280af005c00c8021004a0b2c1268f1309de2502022c03d0c72059423a861d008a015c00c903b0769015e0228639002e059423a861d073e02dc0f78532808b178c31c800f002e005423a861d0cbe17845f38b49093100f633e8639002a059423a842b0bba380c01e4039856225d200bc015002e18f47f88cff008a00e41d58015075a0e6c23a861d00ae061a01eca4b0079015e2ee8165197218e40f180cf1ad501160b28fca8073348c01c82af0cbe08947a485b707e500f605a802d036e024401d81a116f500e615781651a46197c7738cff002a005c31e827f050a068c69d822f1d7202d200bc069002e16dc57e4017802e348c67f847501fe059432f80f3020618746f881e1188218e46dc401781fe33fc58a801708ea040c0b2861d0c7236e42ee8c40802f03cc1cd81e0802b00e4064808d002a005c01e80450c8211d430e8c1b041e1a840948d66808b3b9c02186d1008a11d406986a08073015c00b801508ea010c30e8641011a306c0648039041e025202bc039007a005c00a808d0192190423a861d0382003c6d44039802e07b40b2903b007218740b28e4a807311d4046861d04ca00541de803d002e13f401c838b0436) (ReplayFast.packedGroup 6 0x18c27b800f01120b84797800a8023175400882b3017d01be540832500c6003c4b18675008a272c4c18a630f3e13a448c4063801e018a017c00f005e018e04b832515021732017c02f00c62a04192800f2065018e017805f000a018c4b1800f00c2076400a879115021d84335835f1b5e082433a806e80c700147c2402f800a018c7c2879f00ba2a04192806103b219d4274802e81470c942c3406380c2076402f8e9b12c600140078a811a3e002420880a3012200543c886eb00c6321c05740a3915a17446b0406f8176260a02fc005069500fe2e38011080a2372017c96314c6272c15b806e800b2a04002402b836215aa002c03f0c5e18ec04880030c6e2a0431c83290061000e31d8003013a02ca001c02f0c1a000c051862f00be3732001c62f0c76000c4f8862f0c763cd2001c62f014e02b431780a70c722b54001802b056e18dc01980050a7a03e447440a7814e18bc67940a79502029c05b862f0c6e00cc29e848308d600ac15b80050c42378205bc62f1f01029e31786391e8500be015862f0c6e00cc002863b0c721884305898d005e029c55f89e9056e02dc6f0853d15022b5a05bcaab07220e4c7408ad6814f00bc3178639131a001431d860b014e27844f889ed13b6140c4eb80b7091a1ccc62b88bd05c627da05bc39107263a044f940a7803a18bc31b8033016614f42ab80a700560adc0178639131a18842818d210a6618bc1718677038902ce3178a811f01029e015802f0c5e18e44c6863700660014310860b00062acc053853d015b2a0457340a7856e37841c883931d022b9a052c53d0a822bba017ca811bfd00ae007862f1929001e2d6802e800b18e431d8005013a2a043e340058c5e18e40028677008a12ec52f40058c7218bc410800500562b9a002c0b30c5e18dc019853d0c72003c003863b13e20adc0018ad508d6208440686210c1a029407c80a718e6001405685950546197c27140b38bb602b631c862f1c0a2082053c62f14e2182c31786391042000c053800f000e18ec4f882b715aa263431b80330c4214f47598c731b5a255a053c39107260e7457340a584be03f2050c2551315026633980ca811f13d42848d848117290c64389b880db18a417e406798a64094019405d8cea01164428a81008a003c526805d149e165c321893112f602b46de87250f22005202ec00f183e294c5408a4d12f602b4513827d0122013400a87911b7a12d2022cc5314a500f68118e70802b300404b86750ce63b34036803d001e019c02e846314d6011449b801500060b84339867508c629ac0228937002a000c295800f00ce406c31d8643012e210444a877d104e29840358e7c80bb19cc01e8c01012e19d452b86250c9a01741718be8807b19d4600809715021e7c00780890c9a0b943128de91c0229644be81f1007a24ca044c05d0ba2036c1f7403d83b600f2036c0af0c7619cc02886751802025c0448d1f203602c40d88dbf13fa18940364089a05627ea006c00d06c5021655d8947047e285a041c515037d01be32982d6803b08cc00e403f85c614ca00eca810a6616dc01f8a810a66007473c85dd0bb6197c00789ab15ca2b844aa81db1d0a020c6c68e5d00de145406085f081072ab46568ac080e73dbc018406f801e26ac306863b093227b41c882b71b9d007601f8a810a6639e41978e850f3e191400e8a6880a702cc1598cb2807f014c01f86d300de19d45408a6280df190c0078083079e19d44bf89ff05723eac49a8edf03b6299c71681a714c900fe029800f150214cc01f806f0cea27fa037c5db0c86003c04182b90cea298c1978a651c5a076c79f893480bf23743f040538da63b34023c2e3012100fe33a897e807719dc02840319146007657d867711a62a0446a800f001621bc2c2801d0062236401f88870076016c057403f9e063b8201dc9630c762ecc80d836500f2347c0588217081500c633b88d3003a176c0078a810b0a23544b188cb00161e7c03989c311923b342ca846f110e0adc3168c831e2e00ca00ec00f0cee234c540858510de007446a89631196002c04c8031007617443cf80731ec22324766846f110e02d47598b170a7a014c019403b803a00c445a800f0cee234c540858511aa258c00588d9007614fc656871f117e0e4427a8e5d1b1a213c7e9805f00862c6200ec67711a62a0446a89631196003c005809909f22bec4378585003a22d403786610ba2236429f8071015e3494464846f1d66221c80d8344803b003c33b88d315022bec2c284f90016026400e8c0b00e60d2401f804680e719dc469896311961e7c464846f001e2a042c288d50016026405781f30572321c41a8032803b003c5408afb0b0a21bc005809911b20074057859d043e0dac063406f801e19dc4698a8115f6161443784f911aa258c465800b013222d403788d900e202bc1a48b131f6501c664387971ba501be57d886f0cee234c54088d512c6232c007800b0f3e2324237806f14aa15740d388870fca00ca037c8b5001e19dc4698a8115f6161446a89630c3a180c30288bf0cd2334c2e383931dda0fb457b40479d9a35e405a8af4807f13fc15982ab00de00fc023864680df17541b0846880ab2664473807b12450036006867500a901b625e864c80ab01540068a811016003c3ea806f01221f9c03681d70f7901b603680711046))) (q (q (ReplayFast.packedGroup 6 0x3c00b8557152a014c5c88cf7018a00cc2bc8b8511d60a7c18d40c58a5623740bb40bb9cd23a7c45e40538f3e07640078c9503b600f409f81650bba16dc02982af068501b60ed853d00da23c4314849b0aea0ae4322802d05a61ba433d8963016501b6314853d03b60ae4679846b00da320c3af85950ac23bc405d403b8076026200cc3f7015100260048018810b0024042405580120152018c009006100e60048038818300240d04033801200ca05dc009090502ce004898c815b002444140a7801219e2052c009102102760048a1a813700244d340998012281204ac009154d024600489da811f00244a3408d80122662040c009155501fe0048a4480fb0024412407380122412035c00911c10196004898880c300244ba405f801225c2027c00913a1013600489e0808f00244a64043801224fa01bc009142d00be00489bc805700244944029801223f2013c00912a1008e004890e80430024477401580122432005c00914fa003c62c8021002a3b34004800f18b2008400a89f700462b3c37286f10e7619dc5758963003a2c84004896300162a0400c8393157600ac0534023995600240078c5913ee008400a89630cfa13d400e8adb08de2a04044801912ba3acc0528749006500860048036802b00240078c591446002c48e867715d6258c1b6801c801732ac03980098016008c0048061033e0054520802300120184007800b15f600840144009801223c2010c02106a10026013802f001e2bec5408009001613d401185b71cba010c03f81fb039602040ff82c707e21b4403e8d1c805f011c4784027802a3832011c8f105c6024454080150c860bfc7c0401f8bae092c0ef4015803e005404b8065005e024200ac01f0046002c026804f00c200546118043099900560138c01002a1e443b08023009e01840ec855f0bfa1bac00782d30175013e00f85dd003e3c9400540278016013400f8091004e0c92026c00b004601340308ff1003d01360ec804d003e002c06681d900160c9460080150f221d842b183911b0a0c9460080150f221d842af85fd0dd6003c04c404d801e013404880150f221d84375805e805f01041924023818223c200fc08d003e155c0278023005d013e007801f1802025c0278557005e19d404a892f1b7a25e200fc06b003d013e0358791002a007e048809d1ede013c00589630202007c047409580d6190c3b6800f00161fb44b1867d0b1600b400e80c308fa11bc04a8973123e26146e9853d18b21e0c05b895e812b01ac04a892b12760ae477440958dd636f40ed89d31802165c64389ba811b025404684f700d6003c1a880b2811b01ac0078351064a00543c886eb0ec2300404b806103b2375c2af85fd05a6316423f800a80d702540358349015a3b34046406b8aae008202fcd9f0175008e31d8d1f01e900660188f810046258c00e8f6f122e017c002806b143e00647c289f28033003c4d88963003a008c02f8019159211b416e839110c21eea02fc05f15de031450f8963003a19f456b846f09ea29dc00789b12056133c4f986210c6e3174019405f80be13d47b789630032003c04d85d106a20bdc26780c7811e3e8202fcf6f122e258c00e805f143e008c53b800f06da26c2062cf6f122e258c00e81450cfa2b5c2378019156a29dc5fb87510e0640ac76989f280333e044d28f81122e258c00e8023003201ac50f800509ee133a00ccf8112c6006450880a680d7003c4d88ac9000a01aa02fc3471f023c6402f406384f209dc03140c398a6019e478889700ce03fc0058a5e80cf297c03380c18096002a033ca5f0182296419280150f221bac3b0800f12fa019c186806103b2367a060ca5f112e227c0054067809a165c13e80668083010435b40bf80820e2205bc0410ab901f6020807c8167010466140b1808222b2057c0411ae502b6020850c814f01045e840a38082387a050c0411d91026e0208d78812701047794089808227ba043c04118d501be020861680c70104332404b85c62262015c0410095008676680a305ce02440108e3300c1008600782e7064a190c0158f8080330e7c2a9802100321754049838f014202c2015c2e70cea0c9403189830dca0b9c33a832500de296415b80910c4e1ba40768a6308de19ec44e853b1026278c015406f85ce0c9433a82a880c7190c011c00f004501761f1851080af15ec043405180162afa020c8f10b6e19642f54037812e00da005c64300160104655800b0082014402e8557012200543c88761009a190c7a78dcd005e3cfc188405180163832020c0511d9a0104540806e80a30104540800b00c60104005800f00a2406c60582af00ae2372037c32500162902031c3251481014603081d9002a1e4437580970c860b6464a40418016010404e8e0c8083002c3218005001e00543c886fb0082406c3358ecd06a6018c4d7806f041208ec64a867300a101be2e88fef09a90146677805080c701047668007001600ba02bc5d5049d010602b80150f221d84600800b0c8619cc33a8cab008229046fc83910536026a020c673002a1e443758097001e3b343ef80410189015e0058a81005f408c02b8a4080170014005802f002a19d402287950e76258c36780890f36123a017cd1f09f2258c048866b0ba200440ef8d91037e06bc7e685ef06922822005c05d0f3e00bc037901b1802) (ReplayFast.packedGroup 5 0x1ba41fc826d10460c9c796808b0172064c006401f92c600746298015002219f4040846f15f6023c007808d15020024002800b0a7e01fc7598091203640ac03c8207068a085c1088cc08023314c5408009002a0014629896300920252002c0051422314c5408009000a124408680330a7a0104007879f002a258c00e808d0102078c03f8073012211bc01b82b7189e05141aa8de4800b17444b180051f4600440108d1f0cd602c419681de80231744008860b007d004668f8010800b001468f80110ba200142f5859512c61e7c62980b3002a2a04004800f011a020405b808f0122076c31682b70f02320c0194015803e314c0058a810012258c00a8038803f106c00f85d10836258c01180050cd2265c06d80828047174420d89631f46008c334866b1ada02c2011c5d1083600864b182f7018d007e2e8801f0c16001466984f500c617ba00fc96303c6124404f8d1f003d005657d801502be2a04004801712c616ec00e805300e20fdc29f841b001e008427a802f040609d401180270056010c237805e8047057c54081db00f61c7c58c839111e2218412b4021950200240598051008a01347598046802b2a04004801712c616ec00e805300e214fc01080b300a2011402680151d66028c02340219502002400b89630b76007402980710a7e015401880290046008448a806a80ab029c78c402f801e00bc061830d06da0272017c46f00aa0264017805f8c5a2b2a02ac2b9028a2fdc3a587510ec61c0c3108de7191100e600b8049003a013c03a80710016003c29f858d00be026c316846f0062149c02a806100720aec76e4055802e002c00e8049009e01d41fb8071001e163401884f500ca155c13a8089040601540508b35005a0dbc1b384cf0e922cc459e860d0c8a23743338c0f08b9028627a80b5027a14e2018c7ed006101c600e8e1306b618ec04b800f001614fc334850103e201c45f2874d0ee2374405080ac80e3026c04e802703b601c203ac00b0a7e005c04a807f010213d403a8091014340ac018407588de003c0468c4f1d661bf40478ff1011201cc80b80368093005c027801d0016014c040800f011a01fc0558489000a11b429f866b009201cc0518559011e406c75980908093003c046836d009200dc1ad809080a71224002866b00a60ebc34185951ea9014e24480051a3e14c42808683194a165411e404f99da0284409807518c606045454017802e23c2025c677009d005e00b8cd10039005e6b2879f002e33cc31c80530152012c171800a80970ebc05d401785c61e7c02580a90c7211d400780170aae2a542648053001628b41fb80c50b6e2e3a062c63908ea)) (q (ReplayFast.packedGroup 4 0xacc334851b017e3bc40088213044e1944000c00100d223c2000c02d0182006c0db800100ae2de2008c0110a45007e3068499000500560ab8bf501d6311c0374013810e0b6a003cc53002a002c00f8023000e182c7f788dd1815001e669800713be302a003c5d10b8e10340098007000a0094335800311ba32cc558402599a609542e885c70026009433389b7012500960028669000613bc6ad4023803e005400585d1004602bc058860b19a6171c01380251c1217bc68b866e804f001412c8c431d4219ba011c01f002a002c0068d6500ee1744002800f138617bc5e98d4b0556027c0018bbd06a203fc01688b902d5007e00a81d70015005e0ed8c870dd21be415c8058802b001400a801f00422a0457d800d0066001401e800900460294013801700da019a013c00903b6009c00e80290dda3ea2014c02303b608fc15c86dd0dfa1dbc4118a85130e0c9c2e08d530172051c1ac844e804f076c15c847709de32d437e876f130e050c6a9402398ca393a010c00f000a325200fc0050075005602580bc80230fc4671400d9d9623c42cf8e0111ba116c3974005801a258c002804e801b2bec6298a8100120014005801512c60074007808d011e004433e8081003e00dc042805b006e0ae423781db00fa14fc048862d189e338426986dd0dfa) (ReplayFast.packedGroup 3 0x82a00040038dfb13860004003863b012e00140058a810012252c010803b002e00f2000c94b11e2004400280030c7200042f5865f003e0e4431789c3029e34bc0058a81001e0024006860f006a2e2c7e488911876073411a8307192a236c01e40018026270c008862f001a00145408ecd029e17c411382130001004e00280110c72003402e8f55003d00462f5864f002200347668615002617c44e1800b0bb60014006803311ba19a428c845908b6007400c8bac8023270c008800d000a053c78785eb0cc230e400a8fef1fe9004600885d914f100462f88ebf1d9a00144e1814f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26047 : (runProg 6 (evenMask 217) (s26047,get4 s26047 0) p26047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h36 h64 h69 h74 h79 h84 h96 h104 h108 h119 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4438 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z947 84),(R Z5514 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1898,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z270,(R Z4797 u12 12),Z270,Z270⟩,⟨Z1126,(R Z5659 u36 36),Z1126,Z1126⟩,(R u121 Z2125 121),Z3339⟩,⟨⟨(R u74 Z480 74),(R Z5000 u36 36),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1391,Z6808,Z1391,Z1391⟩,Z2401,Z3595⟩,⟨⟨Z692,(R Z5345 u96 96),Z692,Z692⟩,⟨(R u65 Z1694 65),Z7491,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2647,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z5579,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1931,Z3018⟩,⟨⟨(R u7 Z310 7),(R (R Z4834 u12 12) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1177 u119 119),Z5708,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2196,Z3386⟩,⟨⟨(R Z518 u12 12),Z5204,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1443 u96 96),Z6965,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2459,Z3675⟩,⟨⟨Z774,Z5380,Z774,Z774⟩,⟨Z1744,(R Z7592 u104 104),Z1744,Z1744⟩,(R u120 (R u84 Z2699 84) 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4634,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5603 u96 96),Z1038,Z1038⟩,Z1977,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z341 7),(R Z4869 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z5766,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2254,Z3458⟩,⟨⟨(R Z597 u108 108),(R Z5247 u36 36),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1498 u125 125),Z7025,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2518 57),Z3727⟩,⟨⟨(R u1 Z817 1),(R Z5432 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z7674 u108 108),Z1763,Z1763⟩,(R (R Z2741 u54 54) u61 61),(R Z4207 u36 36)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4738 u12 12) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1075 u69 69),(R Z5625 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R Z2053 u36 36) u56 56),(R u126 Z3208 126)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4935,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1326 74),Z5826,(R u74 Z1326 74),(R u74 Z1326 74)⟩,Z2339,Z3533⟩,⟨⟨Z654,(R Z5315 u36 36),Z654,Z654⟩,⟨(R (R Z1600 u79 79) u96 96),Z7333,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R (R Z2585 u54 54) u58 58),Z3776⟩,⟨⟨(R u84 Z891 84),Z5471,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1847,(R Z7817 u119 119),Z1847,Z1847⟩,(R u126 Z2816 126),Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4443 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R Z5523 u36 36),Z969,Z969⟩,Z1905,(R u121 Z2953 121)⟩,⟨⟨Z288,(R (R Z4813 u12 12) u96 96),Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z5665 u36 36),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2136,Z3353⟩,⟨⟨(R u74 Z484 74),Z5016,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1395,Z6920,Z1395,Z1395⟩,(R Z2426 u63 63),Z3632⟩,⟨⟨(R u7 Z707 7),(R Z5350 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z7522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2660 u119 119),Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1014 84),(R (R Z5589 u36 36) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3032 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4842 u12 12) u36 36),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),Z5718,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2228,Z3424⟩,⟨⟨Z535,Z5220,Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6978 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2463,Z3690⟩,⟨⟨(R Z783 u12 12),Z5393,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1751,(R Z7596 u119 119),Z1751,Z1751⟩,(R u120 Z2703 120),(R Z3995 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z5609 u96 96),Z1051,Z1051⟩,(R u7 Z1987 7),(R u64 Z3089 64)⟩,⟨⟨(R u71 Z361 71),(R Z4874 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3472⟩,⟨⟨Z620,Z5268,Z620,Z620⟩,⟨(R u126 Z1536 126),Z7202,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2542 121),Z3735⟩,⟨⟨(R u65 Z845 65),(R Z5436 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),(R Z7728 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2767 u119 119) u125 125),Z4227⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4775 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R Z5630 u96 96),Z1082,Z1082⟩,Z2083,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4953 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,Z5845,Z1346,Z1346⟩,(R Z2346 u125 125),Z3563⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5319,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1614,(R Z7342 u119 119),Z1614,Z1614⟩,Z2602,Z3783⟩,⟨⟨Z899,Z5479,Z899,Z899⟩,(R (R Z1865 u104 104) u108 108),(R u120 Z2917 120),Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4461 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R Z5527 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1919 u69 69),(R u121 Z2961 121)⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4826 u12 12) u36 36) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1146 7),(R Z5678 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3372⟩,⟨⟨(R u74 Z488 74),Z5036,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1422 84),Z6934,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2432,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z5357 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z7556 u119 119),Z1712,Z1712⟩,(R Z2664 u119 119),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4583,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),(R (R Z5593 u36 36) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1960,(R u121 Z3046 121)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4853 u12 12),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u120 Z1224 120),Z5734,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2236 u108 108),Z3441⟩,⟨⟨(R Z545 u79 79),(R Z5237 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1481,Z6986,Z1481,Z1481⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3696⟩,⟨⟨Z802,Z5406,Z802,Z802⟩,⟨Z1755,(R Z7622 u119 119),Z1755,Z1755⟩,(R u84 Z2708 84),(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R Z5613 u96 96),Z1058,Z1058⟩,(R u7 Z1995 7),(R Z3119 u128 128)⟩,⟨⟨(R u71 Z366 71),(R Z4885 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z5794,Z1288,Z1288⟩,(R (R Z2319 u46 46) u61 61),Z3498⟩,⟨⟨Z635,Z5283,Z635,Z635⟩,⟨(R Z1547 u96 96),(R Z7253 u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2550 121),Z3741⟩,⟨⟨(R u65 Z853 65),(R Z5441 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z7750 u108 108),Z1797,Z1797⟩,(R u126 (R u120 Z2800 120) 126),Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4784 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5636 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2100 57),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u74 Z469 74),(R (R Z4979 u36 36) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1363,Z5864,Z1363,Z1363⟩,(R u126 Z2382 126),Z3569⟩,⟨⟨Z682,Z5325,Z682,Z682⟩,⟨(R u64 Z1626 64),(R Z7387 u119 119),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2611,Z3806⟩,⟨⟨(R u84 Z904 84),Z5492,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1869 u104 104) u108 108),(R (R u120 (R (R Z2929 u104 104) u119 119) 120) u128 128),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4487 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1006 84),Z5549,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z1923 u69 69),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z4830 u12 12) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1163 71),(R Z5691 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2183 u108 108),Z3380⟩,⟨⟨(R u74 Z492 74),Z5047,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1430,Z6953,Z1430,Z1430⟩,(R u127 Z2441 127),Z3661⟩,⟨⟨(R u7 Z723 7),Z5371,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u36 36),Z7588,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u120 Z2693 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R Z5599 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z1973 u104 104),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z337 7),(R Z4861 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5745,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2240 u108 108),Z3449⟩,⟨⟨Z578,(R Z5241 u96 96),Z578,Z578⟩,⟨Z1490,(R Z6997 u108 108),Z1490,Z1490⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3712⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5420,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1759,Z7661,Z1759,Z1759⟩,(R u84 Z2712 84),Z4191⟩⟩,⟨⟨⟨Z141,Z4695,Z141,Z141⟩,⟨(R Z1070 u69 69),(R Z5619 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2018 71),(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R Z4899 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z5809,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,Z2325,Z3524⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5301,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1564,Z7320,Z1564,Z1564⟩,Z2563,Z3756⟩,⟨⟨Z864,Z5460,Z864,Z864⟩,⟨Z1814,(R (R Z7759 u104 104) u108 108),Z1814,Z1814⟩,(R u126 (R u120 Z2809 120) 126),Z4271⟩⟩,⟨⟨⟨Z265,(R Z4789 u12 12),Z265,Z265⟩,⟨Z1106,(R Z5643 u96 96),Z1106,Z1106⟩,(R u121 Z2117 121),Z3319⟩,⟨⟨(R u74 Z476 74),(R Z4985 u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1379,Z6410,Z1379,Z1379⟩,(R u126 Z2390 126),Z3589⟩,⟨⟨Z686,(R Z5341 u96 96),Z686,Z686⟩,⟨(R u1 Z1668 1),Z7446,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2620,Z3823⟩,⟨⟨Z910,(R (R Z5509 u36 36) u96 96),Z910,Z910⟩,Z1885,(R u57 Z2941 57),(R Z4430 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4439 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z948 84),(R Z5515 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1899,(R u121 Z2949 121)⟩,⟨⟨Z271,(R (R Z4800 u12 12) u96 96),Z271,Z271⟩,⟨Z1127,(R Z5661 u36 36),Z1127,Z1127⟩,(R u121 Z2126 121),Z3341⟩,⟨⟨(R u74 Z481 74),Z5008,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1392,Z6823,Z1392,Z1392⟩,Z2402,Z3596⟩,⟨⟨(R u74 Z695 74),(R Z5346 u96 96),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u65 Z1695 65),Z7492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2649,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4539,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),Z5582,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1937,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4836 u12 12) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5710,Z1182,Z1182⟩,Z2198,Z3388⟩,⟨⟨Z522,Z5206,Z522,Z522⟩,⟨Z1447,Z6975,Z1447,Z1447⟩,(R u64 Z2460 64),Z3677⟩,⟨⟨(R Z779 u12 12),Z5382,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,(R Z7593 u108 108),Z1746,Z1746⟩,Z2700,(R Z3975 u12 12)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4635,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1041,(R Z5604 u96 96),Z1041,Z1041⟩,(R u7 Z1981 7),Z3071⟩,⟨⟨(R u7 Z342 7),(R Z4870 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5768,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2264 u12 12) u36 36),Z3469⟩,⟨⟨Z599,(R Z5251 u36 36),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z7026 u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2535 121),Z3729⟩,⟨⟨(R u1 Z823 1),(R Z5433 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z7675,Z1764,Z1764⟩,(R (R Z2744 u54 54) u61 61),Z4211⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4745 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,(R Z5626 u96 96),Z1076,Z1076⟩,(R Z2054 u56 56),(R u126 Z3209 126)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4939 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u74 Z1328 74),Z5830,(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R Z2342 u125 125),Z3534⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5316,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1611,Z7336,Z1611,Z1611⟩,(R (R Z2586 u54 54) u58 58),Z3778⟩,⟨⟨(R u84 Z892 84),Z5473,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,Z7821,Z1848,Z1848⟩,(R u126 Z2818 126),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4447 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z997 84),(R Z5524 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1908,(R u121 Z2955 121)⟩,⟨⟨Z290,(R Z4817 u12 12),Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5670 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2138,Z3355⟩,⟨⟨(R u74 Z485 74),Z5017,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1398,Z6925,Z1398,Z1398⟩,Z2428,Z3633⟩,⟨⟨(R u7 Z710 7),(R Z5352 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z7527 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2661 u119 119),Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),(R (R Z5590 u36 36) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4845 u12 12) u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5723,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2232,Z3425⟩,⟨⟨(R Z540 u79 79),(R Z5222 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6979,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u64 Z2471 64),Z3691⟩,⟨⟨Z795,Z5395,Z795,Z795⟩,⟨Z1752,(R Z7608 u108 108),Z1752,Z1752⟩,(R u120 Z2704 120),(R (R Z3997 u12 12) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4655,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R Z5610 u96 96),Z1053,Z1053⟩,(R u7 Z1990 7),(R u64 Z3090 64)⟩,⟨⟨(R u71 Z362 71),(R Z4881 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5779,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3475⟩,⟨⟨Z621,Z5273,Z621,Z621⟩,⟨(R u126 Z1544 126),Z7205,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2544 121),Z3737⟩,⟨⟨(R u65 Z847 65),(R Z5437 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u36 36),Z7742,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2769 u119 119) u125 125),Z4235⟩⟩,⟨⟨⟨Z189,(R Z4777 u12 12),Z189,Z189⟩,⟨Z1088,(R Z5632 u96 96),Z1088,Z1088⟩,(R u57 Z2086 57),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4956,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5848,Z1347,Z1347⟩,(R Z2347 u125 125),Z3564⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5320,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u64 Z1615 64),(R Z7358 u108 108),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2607,Z3801⟩,⟨⟨(R u84 Z901 84),Z5484,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1866 u104 104) u108 108),(R (R u120 (R (R Z2925 u104 104) u119 119) 120) u128 128),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4462 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5528 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1920 u69 69),(R u121 Z2962 121)⟩,⟨⟨(R Z295 u69 69),(R (R Z4827 u12 12) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1148 7),(R Z5680 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3373⟩,⟨⟨(R u74 Z489 74),Z5040,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1423,Z6940,Z1423,Z1423⟩,(R u127 Z2433 127),Z3645⟩,⟨⟨(R u7 Z719 7),(R Z5361 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z7562 u108 108),Z1729,Z1729⟩,(R Z2665 u119 119),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R (R Z5594 u36 36) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1968,(R u121 Z3047 121)⟩,⟨⟨Z334,(R Z4854 u12 12),Z334,Z334⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5736,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R Z2237 u108 108),Z3443⟩,⟨⟨(R u74 Z573 74),(R Z5238 u96 96),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1484,Z6993,Z1484,Z1484⟩,(R (R Z2503 u108 108) u128 128),Z3707⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5408,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1756,Z7637,Z1756,Z1756⟩,(R u120 Z2709 120),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z5615 u96 96),Z1060,Z1060⟩,(R u7 Z1996 7),(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z4887 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5796,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2320 u46 46) u61 61),Z3500⟩,⟨⟨Z644,Z5288,Z644,Z644⟩,⟨Z1553,Z7254,Z1553,Z1553⟩,(R u121 Z2551 121),Z3750⟩,⟨⟨(R u65 Z854 65),(R Z5443 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R Z7753 u119 119),Z1799,Z1799⟩,(R u126 Z2803 126),(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4786 u12 12) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5638 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u57 Z2102 57),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u74 Z470 74),(R Z4980 u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1364,Z6054,Z1364,Z1364⟩,(R u126 Z2384 126),Z3570⟩,⟨⟨(R u74 Z683 74),(R Z5327 u96 96),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1659,Z7413,Z1659,Z1659⟩,Z2612,Z3808⟩,⟨⟨(R u84 Z905 84),Z5497,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1870 u104 104) u108 108),(R (R u120 (R Z2930 u104 104) 120) u128 128),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4491 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5557,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1924,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z4831 u12 12) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5696 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2189,Z3382⟩,⟨⟨Z493,Z5049,Z493,Z493⟩,⟨(R u84 Z1434 84),Z6957,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u127 Z2444 127),Z3663⟩,⟨⟨(R u7 Z725 7),Z5373,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z7589,Z1740,Z1740⟩,(R u84 Z2696 84),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4623,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5600 u96 96),Z1023,Z1023⟩,(R Z1974 u104 104),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z338 7),(R Z4862 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5748,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2243,Z3451⟩,⟨⟨(R u74 Z583 74),(R Z5242 u96 96),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1495 u125 125),Z6999,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2507,Z3713⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5426,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1760,(R Z7663 u108 108),Z1760,Z1760⟩,Z2719,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4703,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1072 u69 69),(R Z5620 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u71 Z2021 71),(R u126 Z3205 126)⟩,⟨⟨(R u1 Z402 1),(R Z4924 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u74 Z1317 74),Z5812,(R u74 Z1317 74),(R u74 Z1317 74)⟩,Z2332,Z3527⟩,⟨⟨(R Z650 u69 69),Z5305,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u127 Z1592 127),Z7322,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2576,Z3757⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,⟨Z1815,(R Z7764 u108 108),Z1815,Z1815⟩,(R u126 (R u120 Z2812 120) 126),Z4275⟩⟩,⟨⟨⟨Z267,(R Z4790 u12 12),Z267,Z267⟩,⟨Z1116,(R Z5645 u96 96),Z1116,Z1116⟩,(R u121 Z2119 121),Z3323⟩,⟨⟨(R u74 Z477 74),(R Z4987 u96 96),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1388,Z6719,Z1388,Z1388⟩,(R u126 Z2391 126),Z3591⟩,⟨⟨Z687,(R Z5342 u96 96),Z687,Z687⟩,⟨(R u1 Z1672 1),Z7447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3824⟩,⟨⟨Z915,(R Z5511 u96 96),Z915,Z915⟩,Z1893,(R u57 Z2945 57),(R Z4431 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4441 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z5519 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1900,(R u121 Z2951 121)⟩,⟨⟨Z284,(R (R Z4801 u12 12) u36 36),Z284,Z284⟩,⟨Z1128,(R Z5663 u36 36),Z1128,Z1128⟩,(R u121 Z2128 121),Z3351⟩,⟨⟨(R u74 Z482 74),Z5010,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1393,(R Z6879 u108 108),Z1393,Z1393⟩,Z2423,Z3613⟩,⟨⟨(R u74 Z696 74),(R Z5347 u96 96),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1698 65),Z7495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R (R Z5587 u36 36) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3021 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4839 u12 12) u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5713,Z1184,Z1184⟩,Z2207,Z3390⟩,⟨⟨Z523,(R Z5209 u96 96),Z523,Z523⟩,⟨Z1464,Z6976,Z1464,Z1464⟩,Z2461,Z3679⟩,⟨⟨(R Z780 u12 12),Z5383,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1749,Z7594,Z1749,Z1749⟩,(R u84 Z2701 84),(R Z3983 u12 12)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4643,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,(R Z5606 u96 96),Z1044,Z1044⟩,(R u7 Z1984 7),(R u64 Z3077 64)⟩,⟨⟨(R u7 Z343 7),(R Z4871 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5772,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2266 u12 12) u36 36),Z3470⟩,⟨⟨Z609,(R Z5256 u36 36),Z609,Z609⟩,⟨(R u126 Z1533 126),(R Z7032 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2538 121),Z3732⟩,⟨⟨(R u65 Z840 65),(R Z5434 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z7676,Z1765,Z1765⟩,Z2764,Z4222⟩⟩,⟨⟨⟨Z185,(R Z4749 u12 12),Z185,Z185⟩,⟨Z1077,(R Z5627 u96 96),Z1077,Z1077⟩,(R (R Z2055 u36 36) u56 56),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4942,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5833,Z1336,Z1336⟩,(R Z2344 u125 125),Z3545⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5317,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1612,Z7337,Z1612,Z1612⟩,Z2589,Z3780⟩,⟨⟨(R u84 Z894 84),Z5474,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1854,(R Z7822 u119 119),Z1854,Z1854⟩,(R (R Z2849 u56 56) u63 63),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4451 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),(R Z5525 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1911,(R u121 Z2956 121)⟩,⟨⟨Z292,(R Z4819 u12 12),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5673 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2157 u46 46) u58 58),Z3357⟩,⟨⟨(R u74 Z486 74),Z5019,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1401,Z6926,Z1401,Z1401⟩,Z2429,Z3635⟩,⟨⟨(R u7 Z713 7),(R Z5353 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z7529,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2662 u119 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4571,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R Z5591 u36 36) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1955,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4847 u12 12) u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5730,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2233,Z3427⟩,⟨⟨(R Z541 u79 79),(R (R Z5235 u36 36) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1475,Z6980,Z1475,Z1475⟩,Z2472,Z3692⟩,⟨⟨Z797,Z5401,Z797,Z797⟩,⟨Z1753,Z7612,Z1753,Z1753⟩,(R u120 (R u84 Z2705 84) 120),(R (R Z3999 u12 12) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4659,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z5611 u96 96),Z1054,Z1054⟩,(R u7 Z1992 7),(R Z3095 u58 58)⟩,⟨⟨(R u71 Z363 71),(R Z4883 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z5781,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2316 u46 46) u61 61),Z3491⟩,⟨⟨Z625,Z5275,Z625,Z625⟩,⟨(R u126 Z1545 126),Z7206,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2547 121),Z3738⟩,⟨⟨(R u65 Z849 65),(R Z5438 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R Z7743 u104 104),Z1793,Z1793⟩,(R Z2770 u125 125),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4778 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5633 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2089 57),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4962,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5855,Z1349,Z1349⟩,(R u126 Z2377 126),Z3566⟩,⟨⟨(R u74 Z679 74),Z5321,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u64 Z1616 64),Z7359,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2608,Z3803⟩,⟨⟨(R u84 Z902 84),Z5486,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1867 u104 104),(R (R u120 (R Z2926 u119 119) 120) u128 128),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4463 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1003 84),(R Z5530 u36 36),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1921 u69 69),(R u121 Z2963 121)⟩,⟨⟨(R Z296 u69 69),(R (R Z4828 u12 12) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),(R Z5685 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u74 Z2171 74),Z3375⟩,⟨⟨(R u74 Z490 74),Z5043,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u84 Z1428 84),Z6947,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u127 Z2435 127),Z3647⟩,⟨⟨(R u7 Z720 7),Z5365,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,Z7568,Z1731,Z1731⟩,Z2666,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4607,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),(R (R Z5596 u36 36) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R Z1971 u104 104),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R Z4857 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,(R Z2238 u108 108),Z3445⟩,⟨⟨(R u74 Z574 74),(R Z5239 u96 96),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1485,Z6995,Z1485,Z1485⟩,(R (R Z2504 u104 104) u128 128),Z3708⟩,⟨⟨(R Z806 u79 79),Z5410,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1757,(R Z7648 u108 108),Z1757,Z1757⟩,(R u120 (R u84 Z2710 84) 120),Z4095⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4679,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,(R Z5617 u96 96),Z1062,Z1062⟩,(R u7 Z1997 7),(R Z3121 u108 108)⟩,⟨⟨(R Z386 u104 104),(R Z4892 u12 12),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z5800,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,(R Z2321 u61 61),Z3506⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5290,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1554,(R Z7268 u108 108),Z1554,Z1554⟩,Z2556,Z3753⟩,⟨⟨(R u65 Z856 65),(R Z5444 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z7754 u104 104),Z1805,Z1805⟩,(R u126 Z2806 126),(R Z4263 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z4787 u12 12) u36 36),Z247,Z247⟩,⟨Z1103,(R Z5639 u96 96),Z1103,Z1103⟩,(R u121 Z2112 121),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u74 Z472 74),(R Z4981 u96 96),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1368,Z6362,Z1368,Z1368⟩,(R u126 Z2386 126),Z3572⟩,⟨⟨(R u74 Z684 74),Z5338,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u1 Z1663 1),(R Z7418 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3809⟩,⟨⟨(R u84 Z906 84),Z5501,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1871,(R u57 Z2939 57),(R (R Z4421 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4506 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),Z5570,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1925,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4832 u12 12) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5700 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2191,Z3384⟩,⟨⟨(R Z514 u12 12),Z5052,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1435 84),Z6959,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2449 u79 79),Z3671⟩,⟨⟨Z758,Z5374,Z758,Z758⟩,⟨Z1741,Z7590,Z1741,Z1741⟩,(R u120 Z2697 120),Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4627,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1030,(R Z5601 u96 96),Z1030,Z1030⟩,Z1975,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z339 7),(R Z4863 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z5755,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2245,Z3454⟩,⟨⟨(R u74 Z584 74),(R Z5243 u96 96),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R Z1496 u125 125),Z7003,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2509 57),Z3715⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨Z1761,Z7665,Z1761,Z1761⟩,Z2735,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4714,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1073 u69 69),(R Z5621 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R Z2024 u104 104) u119 119),(R u126 Z3206 126)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4927,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1320 74),Z5817,(R u74 Z1320 74),(R u74 Z1320 74)⟩,Z2334,Z3530⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5308,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u127 Z1594 127),Z7326,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2581 u54 54) u58 58),Z3763⟩,⟨⟨(R Z887 u20 20),Z5464,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1816,(R (R Z7765 u108 108) u119 119),Z1816,Z1816⟩,(R u126 (R u120 Z2813 120) 126),Z4283⟩⟩,⟨⟨⟨Z268,(R Z4792 u12 12),Z268,Z268⟩,⟨Z1118,(R Z5648 u96 96),Z1118,Z1118⟩,(R u121 Z2121 121),Z3326⟩,⟨⟨(R u74 Z478 74),(R Z4989 u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1389,Z6729,Z1389,Z1389⟩,(R u126 Z2393 126),Z3593⟩,⟨⟨(R u74 Z689 74),(R Z5343 u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1689 65),Z7451,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3825⟩,⟨⟨(R Z940 u20 20),(R Z5512 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1894,(R u57 Z2946 57),(R Z4434 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4442 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5522 u36 36),Z958,Z958⟩,Z1903,(R u121 Z2952 121)⟩,⟨⟨Z287,(R Z4811 u12 12),Z287,Z287⟩,⟨Z1129,(R Z5664 u36 36),Z1129,Z1129⟩,Z2131,Z3352⟩,⟨⟨(R u74 Z483 74),Z5015,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1394,Z6919,Z1394,Z1394⟩,(R Z2425 u63 63),Z3620⟩,⟨⟨Z702,(R Z5348 u96 96),Z702,Z702⟩,⟨(R u65 Z1700 65),Z7506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3839⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1013 84),(R (R Z5588 u36 36) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4840 u12 12) u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5715,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2226,Z3422⟩,⟨⟨Z529,Z5213,Z529,Z529⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6977 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u64 Z2462 64),Z3689⟩,⟨⟨Z782,Z5388,Z782,Z782⟩,⟨Z1750,Z7595,Z1750,Z1750⟩,(R u84 Z2702 84),(R Z3991 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5608 u96 96),Z1046,Z1046⟩,(R u7 Z1986 7),(R u64 Z3088 64)⟩,⟨⟨(R u7 Z344 7),(R Z4872 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5775,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2267 u12 12) u36 36),Z3471⟩,⟨⟨Z615,Z5266,Z615,Z615⟩,⟨(R u126 Z1535 126),Z7178,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2541 121),Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5435 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),(R Z7683 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2766 u119 119) u125 125),Z4226⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4771 u12 12) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1079,(R Z5628 u96 96),Z1079,Z1079⟩,(R (R Z2056 u36 36) u56 56),(R u127 Z3256 127)⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,(R Z2345 u125 125),Z3550⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5318,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u64 Z1613 64),Z7341,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2596,Z3782⟩,⟨⟨Z895,Z5476,Z895,Z895⟩,⟨Z1860,(R Z7842 u119 119),Z1860,Z1860⟩,(R (R Z2850 u56 56) u63 63),(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4454 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1000 84),(R Z5526 u36 36),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1914,(R u121 Z2957 121)⟩,⟨⟨Z293,(R Z4824 u12 12),Z293,Z293⟩,⟨(R u7 Z1143 7),(R Z5674 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3359⟩,⟨⟨(R u74 Z487 74),Z5027,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1407,(R Z6931 u119 119),Z1407,Z1407⟩,(R u127 Z2430 127),Z3642⟩,⟨⟨(R u7 Z714 7),(R Z5356 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z7555,Z1706,Z1706⟩,Z2663,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R (R Z5592 u36 36) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1957,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z332 71),(R Z4852 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5732,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2234,Z3430⟩,⟨⟨(R Z544 u79 79),(R Z5236 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1476,(R Z6981 u119 119),Z1476,Z1476⟩,Z2484,Z3694⟩,⟨⟨Z799,Z5404,Z799,Z799⟩,⟨Z1754,Z7621,Z1754,Z1754⟩,(R u84 Z2707 84),(R Z4023 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R Z5612 u96 96),Z1056,Z1056⟩,(R u7 Z1993 7),(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4884 u12 12),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,Z5784,Z1282,Z1282⟩,(R (R Z2318 u46 46) u61 61),Z3495⟩,⟨⟨Z631,Z5277,Z631,Z631⟩,⟨(R u126 Z1546 126),Z7217,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2548 121),Z3739⟩,⟨⟨(R u65 Z851 65),(R Z5439 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z7744 u108 108),Z1794,Z1794⟩,(R (R Z2771 u119 119) u125 125),Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4782 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5634 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2095 57),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u74 Z467 74),Z4964,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1358,Z5858,Z1358,Z1358⟩,(R u126 Z2380 126),Z3568⟩,⟨⟨Z680,Z5322,Z680,Z680⟩,⟨(R u64 Z1624 64),Z7377,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2610,Z3805⟩,⟨⟨(R u84 Z903 84),Z5490,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1868 u108 108),(R (R u120 (R (R Z2928 u104 104) u119 119) 120) u128 128),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4485 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1005 84),Z5540,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z1922 u69 69),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z297 u69 69),(R (R Z4829 u12 12) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1161 71),(R Z5687 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u74 Z2180 74),Z3376⟩,⟨⟨(R u74 Z491 74),Z5045,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1429 84),Z6949,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u127 Z2439 127),Z3651⟩,⟨⟨(R u7 Z722 7),Z5369,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u36 36),Z7578,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2668,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4614,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1021 84),(R Z5598 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R Z1972 u104 104),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z336 7),(R Z4859 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5743,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2239 u108 108),Z3446⟩,⟨⟨(R u74 Z575 74),(R Z5240 u96 96),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1487,(R Z6996 u104 104),Z1487,Z1487⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3710⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5413,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1758,Z7650,Z1758,Z1758⟩,(R u120 (R u84 Z2711 84) 120),Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4687,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R Z5618 u96 96),Z1067,Z1067⟩,(R u71 Z2016 71),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z387,(R Z4896 u12 12),Z387,Z387⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5805,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,Z2323,Z3517⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5296,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1558,Z7295,Z1558,Z1558⟩,Z2560,Z3754⟩,⟨⟨Z859,(R Z5452 u36 36),Z859,Z859⟩,⟨Z1813,(R Z7755 u108 108),Z1813,Z1813⟩,(R u126 Z2807 126),(R Z4267 u36 36)⟩⟩,⟨⟨⟨Z262,(R Z4788 u12 12),Z262,Z262⟩,⟨Z1104,(R Z5641 u96 96),Z1104,Z1104⟩,(R u121 Z2115 121),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u74 Z473 74),(R Z4984 u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1370,Z6370,Z1370,Z1370⟩,(R u126 Z2388 126),Z3579⟩,⟨⟨(R u74 Z685 74),(R (R Z5340 u36 36) u96 96),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1666 1),Z7428,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2619,Z3818⟩,⟨⟨Z908,Z5504,Z908,Z908⟩,Z1879,(R u57 Z2940 57),(R (R Z4422 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4507 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1009 84),Z5575,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1928,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z4833 u12 12) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5703 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2194,Z3385⟩,⟨⟨(R Z515 u12 12),(R Z5195 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1440 84),Z6961,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2454,Z3674⟩,⟨⟨Z761,Z5375,Z761,Z761⟩,⟨Z1743,Z7591,Z1743,Z1743⟩,(R u120 Z2698 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4631,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5602 u96 96),Z1032,Z1032⟩,(R Z1976 u104 104),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z340 7),(R Z4866 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z5759,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2248,Z3456⟩,⟨⟨(R u74 Z586 74),(R Z5245 u96 96),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1497 u125 125),Z7016,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2512 57),Z3725⟩,⟨⟨(R u1 Z814 1),(R (R Z5431 u36 36) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z7673 u104 104),Z1762,Z1762⟩,(R (R Z2740 u54 54) u61 61),(R Z4206 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4715,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1074 u69 69),(R Z5623 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2052 u36 36),(R u126 Z3207 126)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4933,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1322 74),Z5821,(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2336,Z3531⟩,⟨⟨Z652,(R Z5314 u96 96),Z652,Z652⟩,⟨(R u127 Z1597 127),Z7332,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2582 u54 54) u58 58),Z3775⟩,⟨⟨(R Z888 u20 20),Z5469,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1817,Z7806,Z1817,Z1817⟩,(R u126 Z2815 126),Z4291⟩⟩,⟨⟨⟨Z269,(R Z4793 u12 12),Z269,Z269⟩,⟨Z1124,(R Z5655 u36 36),Z1124,Z1124⟩,(R u121 Z2123 121),Z3328⟩,⟨⟨(R u74 Z479 74),(R Z4995 u36 36),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1390,Z6767,Z1390,Z1390⟩,(R u126 Z2394 126),Z3594⟩,⟨⟨(R u74 Z690 74),(R Z5344 u96 96),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u65 Z1692 65),(R Z7484 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,Z3830⟩,⟨⟨(R u84 Z945 84),(R Z5513 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1895,(R u57 Z2947 57),(R Z4435 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26047 ok26047)
